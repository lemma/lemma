import Proofs.MeaningTypesSteps

/-! Units and owners (`CORE.md` 12, theorem 1 with its corollaries, and theorem 6). They follow from
the soundness of the trusted typing of `Proofs.MeaningTrust`, which the typing of `Specification`
gives: none of this rests on `Soundness`. -/

namespace Lemma.Meaning

namespace MeaningOwners

open MeaningTypes

variable {P : Program} {S : Signature} {σ : Request} {μ : Mode} {τ : ℕ∞}

/-! ## Values of typed terms -/

/-- What a typed thunk is forced to is a value of its type. -/
theorem forced_value (hP : ProgramTyped P S) (hσ : RequestTyped P S σ) {Φ : Frame} {ℓ : Thunk}
    {T : Ty} {v : Value} (h : ThunkT P S σ μ τ Φ ℓ T) (hf : Forces P σ ℓ (.value v)) :
    ValueT P S σ μ τ Φ v T := by
  cases hf with
  | ready => cases h with | ready _ h => exact h
  | term he =>
    cases h with
    | term hf hT hn hm => exact value_moves (sound hP hσ he _ _ _ _ ⟨hf, hT, hn⟩ _ rfl) hm
    | veto => cases he

theorem term_strict {Φ : Frame} {Γ : Scope} {t : Term} {T : Ty} (h : TermTyped P S σ Φ Γ t T) :
    TermT P S σ .strict ⊤ Φ Γ t T :=
  ⟨frame_strict h.frame, h.typed, h.native⟩

theorem site_strict {s : Site} (h : SiteTyped P S σ s) : SiteT P S σ .strict s := by
  cases h with
  | term h => exact .term (term_strict h)
  | parameter hi hD hx => exact .parameter (.spec rfl hi) hD hx
  | «given» hi hD hx ha => exact .given (.spec rfl hi) hD hx ha

/-- A value that is had has its type. -/
theorem has_typed (hP : ProgramTyped P S) (hσ : RequestTyped P S σ) {Φ : Frame} {v : Value}
    {T : Ty} (h : Has P S σ Φ v T) : ValueT P S σ .strict ⊤ Φ v T := by
  cases h with
  | term ht he => exact sound hP hσ he _ _ _ _ (term_strict ht) _ rfl
  | parameter hs ht hd =>
    rcases hs with rfl | rfl
    · exact parameter_outcome hP hσ (site_strict ht) hd _ rfl
    · exact given_outcome hP hσ (site_strict ht) hd _ rfl

/-- An operand of a typed term that has a value has a value of its type. -/
theorem operand_value (hP : ProgramTyped P S) (hσ : RequestTyped P S σ) {Φ : Frame} {Γ : Scope}
    {e : Term} {E : Base} {v : Value} (hf : FrameT P S σ μ τ Φ Γ)
    (he : HasType P S Γ e (.item E)) (hn : Native P Γ.definition e)
    (hv : Evaluates P σ Φ e (.value v)) : ItemT P S σ μ τ Φ v E :=
  item_of (sound hP hσ hv _ _ _ _ ⟨hf, he, hn⟩ _ rfl)

theorem right_of {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ R l l') : ∀ a ∈ l, ∃ b ∈ l', R a b := by
  induction h with
  | nil => intro a ha; cases ha
  | cons hr _ ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨b, hb, h⟩ := ih a ha
      exact ⟨b, List.mem_cons_of_mem _ hb, h⟩

/-- The values of operands, and that they are of the types of the operands. -/
theorem operand_values (hP : ProgramTyped P S) (hσ : RequestTyped P S σ) {Φ : Frame} {Γ : Scope}
    {es : List Term} {Es : List Base} {vs : List Value} (hf : FrameT P S σ μ τ Φ Γ)
    (hts : HasTypes P S Γ es Es) (hn : ∀ e ∈ es, Native P Γ.definition e)
    (hv : List.Forall₂ (fun e v => Evaluates P σ Φ e (.value v)) es vs) :
    List.Forall₂ (ItemT P S σ μ τ Φ) vs Es :=
  vals_items hf hts (hv.imp fun _ _ h Γ T ht => sound hP hσ h _ _ Γ T ht _ rfl) hn

/-- Walks of terms of one frame that find values evaluate every term. -/
theorem walked {Φ : Frame} {es : List Term} {vs : List Value}
    (h : Walks P σ (es.map fun e => (Φ, e)) (vs.map .value)) :
    List.Forall₂ (fun e v => Evaluates P σ Φ e (.value v)) es vs := by
  have := MeaningScales.walked_values h
  rwa [List.forall₂_map_left_iff] at this

/-! ## Measures of values -/

/-- A measure that a value of a type has, under ranges too, is a value of the measure type. -/
theorem measure_end {Φ : Frame} {u : Value} {X : MeasureOf} {W : List (Nat × Thunk)}
    {m : MeasureType} (hm : HasMeasure u X W) : ∀ {E : Base}, ItemT P S σ μ τ Φ u E →
    E.measured = some m → ∃ q, ItemT P S σ μ τ Φ (.measure q X W) (.measure m) := by
  induction hm with
  | measure =>
    intro E h hE
    cases h with
    | measure ds ha hr ht hd hs ho =>
      cases hE
      exact ⟨0, ItemT.measure (q := 0) ds ha hr ht hd hs ho⟩
    | intermediate => cases hE
  | lower _ ih =>
    intro E h hE
    cases h with
    | @range _ _ _ _ R ha _ =>
      cases R with
      | scalar => cases hE
      | measure m' => exact ih (E := .measure m') ha hE
  | upper _ ih =>
    intro E h hE
    cases h with
    | @range _ _ _ _ R _ hb =>
      cases R with
      | scalar => cases hE
      | measure m' => exact ih (E := .measure m') hb hE

/-- A measure that a value of a type has is of what the measures of the type are of. -/
theorem measure_of {Φ : Frame} {u : Value} {X : MeasureOf} {W : List (Nat × Thunk)}
    (hm : HasMeasure u X W) : ∀ {E : Base}, ItemT P S σ μ τ Φ u E → E.measureOf = some X := by
  induction hm with
  | measure =>
    intro E h
    cases h <;> rfl
  | lower _ ih =>
    intro E h
    cases h with
    | @range _ _ _ _ R ha _ =>
      cases R with
      | scalar => cases ih ha
      | measure m => exact ih (E := .measure m) ha
  | upper _ ih =>
    intro E h
    cases h with
    | @range _ _ _ _ R _ hb =>
      cases R with
      | scalar => cases ih hb
      | measure m => exact ih (E := .measure m) hb

/-- What has a measure, in a value or in an element of it, is a value of the base of the type. -/
theorem yields_item (hP : ProgramTyped P S) (hσ : RequestTyped P S σ) {Φ : Frame} {v u : Value}
    {T : Ty} {X : MeasureOf} {W : List (Nat × Thunk)} (h : ValueT P S σ μ τ Φ v T)
    (hy : Yields P σ v u) (hm : HasMeasure u X W) : ItemT P S σ μ τ Φ u T.base := by
  cases hy with
  | self =>
    cases h with
    | item h => exact h
    | list => cases hm
  | element hℓ hf =>
    cases h with
    | item h => cases h
    | list _ ht => exact item_of (forced_value hP hσ (ht _ hℓ) hf)

/-! ## Owners -/

/-- The owner of a value for a family is that of a measure of a type with an origin for the family,
and where that is a path it has the outcomes of the path. -/
theorem value_owner {Φ : Frame} {u : Value} {E : Base} {G : Nat} {ℓ : Thunk}
    (h : ItemT P S σ .strict ⊤ Φ u E) (hℓ : u.owner G = some ℓ) :
    E.origins G ≠ .none ∧ ∀ π ds, E.origins G = .one π ds →
      ∀ o, Forces P σ ℓ o ↔ Evaluates P σ Φ π.term o := by
  refine ⟨fun none => ?_, fun π ds one => ?_⟩
  · cases h with
    | measure _ _ _ _ _ _ owned =>
      have owned := owned G
      change ownerOf _ G = some ℓ at hℓ
      simp only [Base.origins] at none
      rw [none, hℓ] at owned
      cases owned
    | intermediate _ _ _ _ _ owned =>
      have owned := owned G
      change ownerOf _ G = some ℓ at hℓ
      simp only [Base.origins] at none
      rw [none, hℓ] at owned
      cases owned
    | boolean => cases hℓ
    | number => cases hℓ
    | ratio => cases hℓ
    | text => cases hℓ
    | date => cases hℓ
    | time => cases hℓ
    | range => cases hℓ
    | «instance» => cases hℓ
    | row => cases hℓ
    | index => cases hℓ
  · obtain ⟨-, owned⟩ := item_owner h hℓ one
    obtain ⟨_, e, has⟩ := owned_spec owned
    cases e
    exact has

/-- A thunk that is typed as an instance of one of some definitions is forced to a well typed
instance of one of them. -/
theorem forced_instance (hP : ProgramTyped P S) (hσ : RequestTyped P S σ) {Φ : Frame}
    {ℓ : Thunk} {ds : Finset Nat} {w : Value}
    (h : ThunkT P S σ .strict τ Φ ℓ (.item (.inst ds))) (hf : Forces P σ ℓ (.value w)) :
    ∃ i, w = .instance i ∧ InstanceTyped P S σ i ∧ i.definition ∈ ds := by
  obtain ⟨i, e, hi, hd⟩ := instance_of (item_of (forced_value hP hσ h hf))
  exact ⟨i, e, inst_strict hi, hd⟩

/-! ## Scales -/

/-- A dynamic unit in the expansion of a unit is one that its owner has to declare. -/
theorem factor_sized {F u : Nat} {x : (Nat × Nat) × Int}
    (h : x ∈ (P.expansion F u).factors) :
    x.1.1 ∈ P.sizes F u ∧ x.1.2 ∈ P.dyn F {u} x.1.1 := by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
  rw [Finset.mem_sort] at hy
  refine ⟨Finset.mem_image.mpr ⟨y, hy, rfl⟩, ?_⟩
  simp only [Program.dyn, Finset.singleton_biUnion]
  exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, rfl⟩, rfl⟩

/-- A scale is there when every sizing family has an owner that declares what the expansion of the
unit needs of it. -/
theorem has_scale {F u : Nat} {W : List (Nat × Thunk)} (unit : P.unit F u ≠ none)
    (owners : ∀ G ∈ P.sizes F u, ∃ ℓ, ownerOf W G = some ℓ ∧ ∀ w, Forces P σ ℓ (.value w) →
      ∃ i, w = .instance i ∧ ∀ v ∈ P.dyn F {u} G, IsDeclarer P G v i.definition) :
    HasScale P σ F u W := by
  refine ⟨unit, fun x hx => ?_⟩
  obtain ⟨sized, needed⟩ := factor_sized hx
  obtain ⟨ℓ, hℓ, has⟩ := owners _ sized
  refine ⟨ℓ, hℓ, fun w hw => ?_⟩
  obtain ⟨i, e, declares⟩ := has w hw
  obtain ⟨ds, dynamic, d, hd, same⟩ := declares _ needed
  obtain ⟨found, hfound⟩ : ∃ found, ds.find? (·.1 = i.definition) = some found :=
    Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨d, hd, decide_eq_true same⟩)
  have definition : found.1 = i.definition := by simpa using List.find?_some hfound
  refine ⟨i, ds, found.2, e, dynamic, definition ▸ List.mem_of_find?_eq_some hfound, ?_⟩
  simp [Program.scaleTerm, dynamic, hfound]

/-- The scale of a usable unit of a measure type is there, in the owners of a value of it. -/
theorem measure_scale (hP : ProgramTyped P S) (hσ : RequestTyped P S σ) {Φ : Frame} {q : ℚ}
    {X : MeasureOf} {m : MeasureType} {W : List (Nat × Thunk)} {u : Nat}
    (h : ItemT P S σ .strict τ Φ (.measure q X W) (.measure m))
    (hu : u ∈ m.units) (unit : P.unit m.family u ≠ none)
    (usable : Usable P m.family u m.origins) : HasScale P σ m.family u W := by
  cases h with
  | measure ds _ _ typed declared _ owned =>
    refine has_scale unit fun G hG => ?_
    obtain ⟨π, among, one⟩ := usable G hG
    have owned := owned G
    rw [one] at owned
    obtain ⟨ℓ, hℓ, -⟩ := owned
    have mem := ownerOf_mem hℓ
    refine ⟨ℓ, hℓ, fun w hw => ?_⟩
    obtain ⟨i, e, -, hd⟩ := forced_instance hP hσ (typed _ mem) hw
    exact ⟨i, e, fun v hv =>
      (declared _ mem _ hd).2 v (dyn_mono (Finset.singleton_subset_iff.mpr hu) hv)⟩

/-- A scale term that an owner gives a unit is typed. -/
theorem scale_typed (hP : ProgramTyped P S) {i : Instance} {y : Nat × Nat} {Φ : Frame} {t : Term}
    (hi : InstT P S σ μ i) (h : P.scaleTerm y i = some (Φ, t)) :
    TermT P S σ μ ⊤ Φ (.of i.definition) t (.item .number) := by
  unfold Program.scaleTerm at h
  split at h
  · rename_i ds hu
    obtain ⟨d, found, e⟩ := Option.map_eq_some_iff.mp h
    cases e
    have same : d.1 = i.definition := by simpa using List.find?_some found
    have mem := List.mem_of_find?_eq_some found
    obtain ⟨-, -, all⟩ := hP.units _ _ _ hu
    obtain ⟨-, L, -, typed⟩ := all d mem
    refine ⟨frame_of hi rfl rfl, same ▸ typed, ?_⟩
    have := native_term (terms_scale hu mem)
    rwa [same] at this
  · cases h

/-! ## What is read -/

/-- Every measure that a site has a value with is of this. -/
def Reading (P : Program) (σ : Request) (X : MeasureOf) (s : Site) : Prop :=
  ∀ v Y W, Derives P σ s (.value v) → HasMeasure v Y W → Y = X

/-- A typed term reads as its type says. -/
theorem reading (hP : ProgramTyped P S) (hσ : RequestTyped P S σ) {Φ : Frame} {Γ : Scope}
    {t : Term} {T : Ty} {X : MeasureOf} (h : TermT P S σ μ τ Φ Γ t T)
    (hX : ∀ E, T = .item E → ∀ Y, E.measureOf = some Y → Y = X) :
    Reading P σ X (.term Φ t) := by
  intro v Y W hd hm
  have value := sound hP hσ hd.evaluates _ _ _ _ h _ rfl
  cases value with
  | item value => exact hX _ rfl _ (measure_of hm value)
  | list => cases hm

/-- What sizing reads has no measure: owners are instances, and scales are numbers. -/
theorem sizing_reading (hP : ProgramTyped P S) (hσ : RequestTyped P S σ) {F : Nat}
    {us : List Nat} {W : List (Nat × Thunk)} {s : Site} {X : MeasureOf}
    (hW : OwnersTyped P S σ .strict W) (h : SizingRead P σ F us W s) : Reading P σ X s := by
  intro v Y W' hd hm
  rcases h with ⟨u, -, G, -, Φ, t, ho, rfl⟩ | ⟨u, -, x, -, i, Φ, t, ⟨ℓ, ho, hf⟩, hterm, rfl⟩
  · obtain ⟨_, _, _, typed⟩ := hW _ (ownerOf_mem ho)
    obtain ⟨i, rfl, -, -⟩ := forced_instance hP hσ typed (.term hd.evaluates)
    cases hm
  · obtain ⟨_, _, _, typed⟩ := hW _ (ownerOf_mem ho)
    obtain ⟨j, e, hj, -⟩ := forced_instance hP hσ typed hf
    cases e
    have := sound hP hσ hd.evaluates _ _ _ _
      (scale_typed (μ := .strict) hP (.spec rfl hj) hterm) _ rfl
    cases this with
    | item this =>
      cases this
      cases hm

theorem types_each {Γ : Scope} : ∀ {es : List Term} {Es : List Base}, HasTypes P S Γ es Es →
    ∀ e ∈ es, ∃ E ∈ Es, HasType P S Γ e (.item E)
  | [], _, _, e, he => by cases he
  | _ :: es, _, ht, e, he => by
    cases ht with
    | cons h ht =>
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨_, List.mem_cons_self, h⟩
      · obtain ⟨E, hE, h⟩ := types_each ht e he
        exact ⟨E, List.mem_cons_of_mem _ hE, h⟩

/-- The operands are typed, with measures of one family, or intermediates of one dimension. -/
def Uniform (P : Program) (S : Signature) (Γ : Scope) (es : List Term) (X : MeasureOf) : Prop :=
  ∀ e ∈ es, ∃ E, HasType P S Γ e (.item E) ∧ ∀ Y, E.measureOf = some Y → Y = X

theorem uniform_types {Γ : Scope} {es : List Term} {Es : List Base} {X : MeasureOf}
    (h : HasTypes P S Γ es Es) (all : ∀ E ∈ Es, ∀ Y, E.measureOf = some Y → Y = X) :
    Uniform P S Γ es X := fun e he =>
  let ⟨E, hE, h⟩ := types_each h e he
  ⟨E, h, all E hE⟩

theorem uniform_one {Γ : Scope} {a : Term} {E : Base} {X : MeasureOf}
    (ha : HasType P S Γ a (.item E)) (hE : ∀ Y, E.measureOf = some Y → Y = X) :
    Uniform P S Γ [a] X := fun e he => by
  cases List.mem_singleton.mp he
  exact ⟨E, ha, hE⟩

theorem uniform_two {Γ : Scope} {a b : Term} {E E' : Base} {X : MeasureOf}
    (ha : HasType P S Γ a (.item E)) (hE : ∀ Y, E.measureOf = some Y → Y = X)
    (hb : HasType P S Γ b (.item E')) (hE' : ∀ Y, E'.measureOf = some Y → Y = X) :
    Uniform P S Γ [a, b] X := fun e he => by
  rcases List.mem_cons.mp he with rfl | he
  · exact ⟨E, ha, hE⟩
  · exact uniform_one hb hE' e he

/-- No row of the operator table is of an operator on indices. -/
theorem table_indices {op : Operator} {Es : List Base} {E : Base} (h : Table op Es E) :
    op ≠ .entry ∧ op ≠ .lookup := by
  cases h <;> simp_all <;> constructor <;> rintro rfl <;> simp_all

/-- A row of the operator table has no measure among its operands. -/
theorem table_unmeasured {op : Operator} {Es : List Base} {E : Base} (h : Table op Es E) :
    ∀ E ∈ Es, E.measureOf = none := by
  cases h <;> simp [Base.measureOf]

theorem primitive_uniform {Γ : Scope} {op : Operator} {es : List Term} {T : Ty}
    (hr : RuleType P S Γ (.primitive op es) T) (takes : TakesOneFamily (.primitive op es)) :
    ∃ X, Uniform P S Γ es X := by
  simp only [TakesOneFamily] at takes
  cases hr with
  | plain _ hts ht =>
    exact ⟨.family 0, uniform_types hts fun E hE Y h => by
      rw [table_unmeasured ht E hE] at h
      cases h⟩
  | measuredPlain hts row =>
    cases row with
    | @comparison _ _ F =>
      refine ⟨.family F, uniform_types hts fun E hE Y h => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hE
      rcases hE with rfl | rfl <;> exact (Option.some.inj h).symm
    | @comparisonIntermediate _ _ d =>
      refine ⟨.dimension d, uniform_types hts fun E hE Y h => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hE
      rcases hE with rfl | rfl <;> exact (Option.some.inj h).symm
    | product => simp [Comparison] at takes
    | quotient => simp [Comparison] at takes
    | reciprocal => simp [Comparison] at takes
    | power => simp [Comparison] at takes
    | shiftDuration => simp [Comparison] at takes
    | shiftCalendar => simp [Comparison] at takes
  | @range _ _ _ R ha hb =>
    cases R with
    | scalar k =>
      exact ⟨.family 0, uniform_two ha (fun _ h => (nomatch h)) hb (fun _ h => (nomatch h))⟩
    | measure m =>
      exact ⟨.family m.family, uniform_two ha (fun _ h => (Option.some.inj h).symm) hb
        (fun _ h => (Option.some.inj h).symm)⟩
  | lower => simp [Comparison] at takes
  | upper => simp [Comparison] at takes
  | member ha hb =>
    exact ⟨.family 0, uniform_two ha (fun _ h => (nomatch h)) hb (fun _ h => (nomatch h))⟩
  | @memberMeasure _ _ _ F _ _ _ ha hb =>
    exact ⟨.family F, uniform_two ha (fun _ h => (Option.some.inj h).symm) hb
      (fun _ h => (Option.some.inj h).symm)⟩
  | append => simp [Comparison] at takes
  | top => simp [Comparison] at takes
  | entry => simp [Comparison] at takes
  | lookup => simp [Comparison] at takes

theorem measured_uniform {Γ : Scope} {op : Operator} {es : List Term} {X : MeasureOf}
    {η : List (Nat × Taken Term)} {T : Ty} (hr : RuleType P S Γ (.measured op es X η) T)
    (takes : TakesOneFamily (.measured op es X η)) : Uniform P S Γ es X := by
  simp only [TakesOneFamily] at takes
  cases hr with
  | measured hts row =>
    refine uniform_types hts fun E hE Y h => ?_
    cases row with
    | additive =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hE
      rcases hE with rfl | rfl <;> exact (Option.some.inj h).symm
    | additiveIntermediate =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hE
      rcases hE with rfl | rfl <;> exact (Option.some.inj h).symm
    | absolute =>
      cases List.mem_singleton.mp hE
      exact (Option.some.inj h).symm
    | rounding =>
      cases List.mem_singleton.mp hE
      exact (Option.some.inj h).symm
    | stepping =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hE
      rcases hE with rfl | rfl <;> exact (Option.some.inj h).symm
    | scaled hop =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
      rcases hop with rfl | rfl <;> simp at takes
    | scaledLeft => simp at takes
    | product => simp at takes
    | quotient => simp at takes
    | reciprocal => simp at takes
    | power => simp at takes
    | spanDuration => simp at takes
    | spanCalendar => simp at takes

/-- The reads of a strict operator on uniform operands. -/
theorem uniform_reading (hP : ProgramTyped P S) (hσ : RequestTyped P S σ) {Φ : Frame}
    {Γ : Scope} {es : List Term} {X : MeasureOf} (hf : FrameT P S σ μ τ Φ Γ)
    (hu : Uniform P S Γ es X) (hn : ∀ e ∈ es, Native P Γ.definition e) :
    ∀ s ∈ es.map (fun e => Site.term Φ e), Reading P σ X s := by
  intro s hs
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hs
  obtain ⟨E, hE, hX⟩ := hu e he
  exact reading hP hσ ⟨hf, hE, hn e he⟩ fun E' h => by
    cases h
    exact hX

/-- The reads of an operator on lists that is strict in its bodies: the list, and the bodies, each
typed in the frame of its element. -/
theorem bodies_reading (hP : ProgramTyped P S) (hσ : RequestTyped P S σ) {Φ : Frame}
    {Γ : Scope} {e b : Term} {E E' : Base} {n : Nat} {X : MeasureOf}
    (hf : FrameT P S σ μ τ Φ Γ) (hd : Γ.definition ≠ none)
    (he : HasType P S Γ e (.list E n)) (hb : HasType P S (Γ.bind E) b (.item E'))
    (hne : Native P Γ.definition e) (hnb : Native P Γ.definition b)
    (hX : ∀ Y, E'.measureOf = some Y → Y = X)
    {f : List Thunk → List Value → Option Outcome} {o : Outcome} {rs : List Read}
    {rest : Value → Outcome → List Read → Prop}
    (hh : Headed (.term Φ e) rest o rs) (hd' : AllDerived P σ rs)
    (strict : ∀ v o rs, rest v o rs → ∃ ls, v = .list ls ∧
      Strictly (ls.map fun ℓ => .term (Φ.extend ℓ) b) (f ls) o rs) :
    AllSites (Reading P σ X) rs := by
  have hte : TermT P S σ μ τ Φ Γ e (.list E n) := ⟨hf, he, hne⟩
  refine headed_sites hh hd' (reading hP hσ hte fun _ h => by cases h) ?_
  intro v rs hD h _
  obtain ⟨ls, rfl, bodies⟩ := strict _ _ _ h
  obtain ⟨ls', e', -, hl⟩ := list_of (sound hP hσ hD.evaluates _ _ _ _ hte _ rfl)
  cases e'
  refine strictly_sites bodies fun s hs => ?_
  obtain ⟨ℓ, hℓ, rfl⟩ := List.mem_map.mp hs
  exact reading hP hσ ⟨frame_extend hf hd (wellFormed he).1 (hl ℓ hℓ), hb, hnb⟩
    fun _ h => by
      cases h
      exact hX

/-! ## Keys -/

theorem types_get {Γ : Scope} : ∀ {es : List Term} {Es : List Base}, HasTypes P S Γ es Es →
    ∀ (j : Nat) a, es[j]? = some a → ∃ E, Es[j]? = some E ∧ HasType P S Γ a (.item E)
  | [], _, _, j, a, ha => by simp at ha
  | _ :: es, _, ht, j, a, ha => by
    cases ht with
    | cons h ht =>
      cases j with
      | zero =>
        cases ha
        exact ⟨_, rfl, h⟩
      | succ j => exact types_get ht j a ha

theorem forall₂_get {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ R l l') : ∀ (j : Nat) a, l[j]? = some a → ∃ b, l'[j]? = some b ∧ R a b := by
  induction h with
  | nil => intro j a ha; simp at ha
  | cons h _ ih =>
    intro j a ha
    cases j with
    | zero =>
      cases ha
      exact ⟨_, rfl, h⟩
    | succ j => exact ih j a ha

/-- The family of a measure that matches a part of a key is that of the part. -/
theorem key_family {E : Base} {kind : KeyKind} {X : MeasureOf} (hk : E.key = some kind)
    (hm : E.measureOf = some X) : ∃ F, kind = .family F ∧ X = .family F := by
  cases E with
  | measure m =>
    cases hk
    cases hm
    exact ⟨m.family, rfl, rfl⟩
  | boolean => cases hm
  | scalar => cases hm
  | range => cases hk
  | inst => cases hk
  | row => cases hk
  | index => cases hk
  | intermediate => cases hk

theorem part_family {E : Base} {part : KeyPart} {X : MeasureOf} (hk : E.IsPart part)
    (hm : E.measureOf = some X) : ∃ F, part.kind = .family F ∧ X = .family F := by
  cases E with
  | range R =>
    cases R with
    | scalar => cases hm
    | measure m => exact key_family (E := .measure m) hk.1 hm
  | boolean => cases hm
  | scalar => cases hm
  | measure m => exact key_family (E := .measure m) hk.1 hm
  | inst => cases hm
  | row => cases hm
  | index => cases hm
  | intermediate => cases hk.1

/-- What is read for a part of a key, of an operand of a type, is of the family of the part when its
type says so. -/
theorem family_at (hP : ProgramTyped P S) (hσ : RequestTyped P S σ) {Φ : Frame} {Γ : Scope}
    {es : List Term} {Es : List Base} {parts : List KeyPart} {R : Base → KeyPart → Prop}
    (hf : FrameT P S σ μ τ Φ Γ) (hts : HasTypes P S Γ es Es) (hk : List.Forall₂ R Es parts)
    (fam : ∀ E part X, R E part → E.measureOf = some X →
      ∃ F, part.kind = .family F ∧ X = .family F)
    (hn : ∀ e ∈ es, Native P Γ.definition e) {j : Nat} {a : Term} {v : Value}
    (ha : es[j]? = some a) (hv : Evaluates P σ Φ a (.value v)) : FamilyAt parts j v := by
  intro X W hm
  obtain ⟨E, hE, htyped⟩ := types_get hts j a ha
  obtain ⟨part, hpart, hR⟩ := forall₂_get hk j E hE
  have value := operand_value hP hσ hf htyped (hn a (List.mem_of_getElem? ha)) hv
  obtain ⟨F, hF, hX⟩ := fam E part X hR (measure_of hm value)
  exact ⟨part, F, hpart, hF, hX⟩

/-! ## Products, quotients and powers -/

/-- A family of a well-formed measure type has a dimension that is not empty. -/
theorem family_dimension (hP : ProgramTyped P S) {Γ : Scope} {m : MeasureType}
    (h : MeasureIn P Γ m) : dimension P S m.family ≠ 0 := by
  obtain ⟨u, hu⟩ := h.some
  obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp (h.units u hu)
  have unit := hs
  simp only [Program.unit, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
  obtain ⟨scales, hF, -⟩ := hs
  have typed := hP.families _ _ hF
  by_cases compound : IsCompound P m.family
  · exact typed.nonempty compound
  intro empty
  unfold dimension at empty
  split at empty
  · simp at empty
  · simp at empty
  · split at empty
    · rename_i hz
      exact compound ⟨0, _, _, hz⟩
    · simp at empty

/-- What a result goes into has its dimension. -/
theorem into_dim {d : Dimension} {X : MeasureOf} (h : Into P S d X) : X.dim P S = d := by
  cases X with
  | family G => exact h
  | dimension e => exact h

/-- The result of a well-formed type that is a measure has a dimension that is not empty. -/
theorem result_dimension (hP : ProgramTyped P S) {Γ : Scope} {X : MeasureOf} {U : Finset Nat}
    {O : Nat → Origin} (h : BaseIn P S Γ (X.type U O)) : X.dim P S ≠ 0 := by
  cases X with
  | family G =>
    have h : MeasureIn P Γ ⟨G, U, O⟩ := h
    exact family_dimension hP h
  | dimension d =>
    have h : IntermediateIn P S Γ d O := h
    exact h.nonempty

/-- A value of an operand with a dimension is a measure of it. -/
theorem dimensioned_value {Φ : Frame} {u : Value} {E : Base} {a : Dimension}
    (h : Dimensioned P S E a) (hu : ItemT P S σ μ τ Φ u E) :
    ∃ x X W, u = .measure x X W ∧ X.dim P S = a := by
  cases h with
  | measure =>
    cases hu with
    | measure => exact ⟨_, _, _, rfl, rfl⟩
  | intermediate =>
    cases hu with
    | intermediate => exact ⟨_, _, _, rfl, rfl⟩

theorem product_number {δ : Precision} {k l : Amount} {x y q : ℚ}
    (h : apply δ .multiply [amount k x, amount l y] = some (.value (.number q))) : q = x * y := by
  obtain ⟨-, e⟩ := multiply_exact.mp h
  cases k <;> cases l <;> cases e <;> rfl

theorem quotient_number {δ : Precision} {k l : Amount} {x y q : ℚ}
    (h : apply δ .divide [amount k x, amount l y] = some (.value (.number q))) :
    y ≠ 0 ∧ q = x / y := by
  obtain ⟨zero, -, e⟩ := divide_exact.mp h
  refine ⟨zero, ?_⟩
  cases k <;> cases e
  rfl

/-- A power with a whole exponent is exact. -/
theorem power_number {δ : Precision} {x q : ℚ} {n : Int}
    (h : apply δ .power [.number x, .number n] = some (.value (.number q))) : q = x ^ n := by
  have whole : realOf .power x n = ((x ^ n : ℚ) : ℝ) := by
    show realPower x n = _
    unfold realPower
    rw [Rat.num_intCast, Rat.cast_intCast, Real.rpow_intCast, Real.rpow_intCast, Rat.cast_zpow]
    split_ifs with negative
    · have hx : (x : ℝ) < 0 := by exact_mod_cast negative
      rw [abs_of_neg hx, ← mul_zpow]
      simp
    · rfl
  have approximated : approximate δ .number .power x n = .value (.number q) :=
    Option.some.inj h
  exact Value.number.inj (approximate_rational approximated whole)

/-- A power with a whole exponent that has a value is not one of zero to a negative exponent. -/
theorem power_defined {δ : Precision} {x : ℚ} {n : Int} {v : Value}
    (h : apply δ .power [.number x, .number n] = some (.value v)) : x ≠ 0 ∨ 0 ≤ n := by
  have approximated : approximate δ .number .power x n = .value v := Option.some.inj h
  by_contra undefined
  rw [not_or, not_not, not_le] at undefined
  unfold approximate at approximated
  rw [ite_eq_left ⟨rfl, undefined.1, by exact_mod_cast undefined.2⟩] at approximated
  cases approximated

/-- The value of a product, a quotient or a power of the bases of operands, one at least with a
dimension, is the one that is computed from their dimensions and bases. -/
def Exactly (P : Program) (S : Signature) (op : Operator) (vs : List Value) (d : Dimension)
    (q : ℚ) : Prop :=
  ∃ amounts, List.Forall₂ (fun w a => Amounts P S w a.1 a.2) vs amounts ∧ Computed op amounts d q

/-- The rows with a result that is no measure. -/
theorem plain_exact {Φ : Frame} {δ : Precision} {op : Operator} {es : List Term}
    {Es : List Base} {E : Base} {vs : List Value} {v : Value} (row : PlainRow P S op es Es E)
    (scaling : Scaling op) (items : List.Forall₂ (ItemT P S σ μ τ Φ) vs Es)
    (literal : ∀ x (n : Int), es = [x, .number n] → ∀ u w, vs = [u, w] → w = .number n)
    (h : applied δ op vs = some (.value v)) :
    ∃ q, Exactly P S op vs 0 q ∧ v = .number q := by
  cases row with
  | comparison hc => simp [Scaling] at scaling; rcases scaling with rfl | rfl | rfl <;>
      simp [Comparison] at hc
  | comparisonIntermediate hc => simp [Scaling] at scaling; rcases scaling with rfl | rfl | rfl <;>
      simp [Comparison] at hc
  | product ha hb zero =>
    obtain ⟨u, w, rfl, hu, hw⟩ := two_values items
    obtain ⟨x, X, W, rfl, rfl⟩ := dimensioned_value ha hu
    obtain ⟨y, Y, W', rfl, rfl⟩ := dimensioned_value hb hw
    have h : apply δ .multiply [amount .number x, amount .number y] = some (.value v) := h
    obtain ⟨-, rfl⟩ := multiply_exact.mp h
    have computed := Computed.product (a := X.dim P S) (x := x) (b := Y.dim P S) (y := y)
    rw [zero] at computed
    exact ⟨x * y, ⟨[(X.dim P S, x), (Y.dim P S, y)], .cons .measure (.cons .measure .nil),
      computed⟩, rfl⟩
  | quotient ha hb zero =>
    obtain ⟨u, w, rfl, hu, hw⟩ := two_values items
    obtain ⟨x, X, W, rfl, rfl⟩ := dimensioned_value ha hu
    obtain ⟨y, Y, W', rfl, rfl⟩ := dimensioned_value hb hw
    have h : apply δ .divide [amount .number x, amount .number y] = some (.value v) := h
    obtain ⟨nonzero, -, rfl⟩ := divide_exact.mp h
    have computed := Computed.quotient (a := X.dim P S) (x := x) (b := Y.dim P S) nonzero
    rw [zero] at computed
    exact ⟨x / y, ⟨[(X.dim P S, x), (Y.dim P S, y)], .cons .measure (.cons .measure .nil),
      computed⟩, rfl⟩
  | reciprocal hb zero =>
    obtain ⟨u, w, rfl, hu, hw⟩ := two_values items
    cases hu with
    | @number _ _ x =>
      obtain ⟨y, Y, W', rfl, rfl⟩ := dimensioned_value hb hw
      have h : apply δ .divide [amount .number x, amount .number y] = some (.value v) := h
      obtain ⟨nonzero, -, rfl⟩ := divide_exact.mp h
      refine ⟨x / y, ⟨[(0, x), (Y.dim P S, y)], .cons .number (.cons .measure .nil), ?_⟩, rfl⟩
      have computed := Computed.quotient (a := 0) (x := x) (b := Y.dim P S) nonzero
      rwa [zero_sub, zero] at computed
  | @power _ _ _ n ha zero =>
    obtain ⟨u, w, rfl, hu, hw⟩ := two_values items
    obtain ⟨x, X, W, rfl, rfl⟩ := dimensioned_value ha hu
    cases literal _ n rfl _ _ rfl
    have h : apply δ .power [.number x, .number n] = some (.value v) := h
    obtain ⟨q, rfl⟩ : ∃ q, v = .number q := by
      have h : approximate δ .number .power x n = .value v := Option.some.inj h
      unfold approximate at h
      split_ifs at h <;>
      · unfold exact at h
        split at h <;> cases h
        exact ⟨_, rfl⟩
    have defined := power_defined h
    cases power_number h
    have computed := Computed.power (a := X.dim P S) (x := x) (n := n) defined
    rw [zero] at computed
    exact ⟨x ^ n, ⟨[(X.dim P S, x), (0, (n : ℚ))], .cons .measure (.cons .number .nil),
      computed⟩, rfl⟩
  | shiftDuration => simp [Scaling] at scaling
  | shiftCalendar => simp [Scaling] at scaling

/-- The rows with a result that is a measure. -/
theorem measure_exact {Φ : Frame} {δ : Precision} {op : Operator} {es : List Term}
    {Es : List Base} {X : MeasureOf} {U : Finset Nat} {vs : List Value} {q : ℚ}
    (row : MeasureRow P S op es Es X U) (scaling : Scaling op)
    (items : List.Forall₂ (ItemT P S σ μ τ Φ) vs Es)
    (literal : ∀ x (n : Int), es = [x, .number n] → ∀ u w, vs = [u, w] → w = .number n)
    (h : applied δ op vs = some (.value (.number q))) : Exactly P S op vs (X.dim P S) q := by
  have scalar : ∀ {w : Value} {k : Kind}, k.Numeric → ItemT P S σ μ τ Φ w (.scalar k) →
      ∃ a y, w = amount a y ∧ base w = amount a y ∧ Amounts P S w 0 y := by
    intro w k hk hw
    obtain ⟨a, y, -, rfl⟩ := numeric_item hk hw
    cases a
    · exact ⟨.number, y, rfl, rfl, .number⟩
    · exact ⟨.ratio, y, rfl, rfl, .ratio⟩
  cases row with
  | additive hop =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with rfl | rfl <;> simp [Scaling] at scaling
  | additiveIntermediate hop =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with rfl | rfl <;> simp [Scaling] at scaling
  | absolute => simp [Scaling] at scaling
  | rounding hop => simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
                    rcases hop with rfl | rfl | rfl <;> simp [Scaling] at scaling
  | stepping hop => simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
                    rcases hop with rfl | rfl | rfl <;> simp [Scaling] at scaling
  | scaled hop ha hk into _ =>
    obtain ⟨u, w, rfl, hu, hw⟩ := two_values items
    obtain ⟨x, Y, W, rfl, rfl⟩ := dimensioned_value ha hu
    obtain ⟨a, y, rfl, hb, amounts⟩ := scalar hk hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with rfl | rfl
    · change apply δ .multiply [amount .number x, base (amount a y)] = _ at h
      rw [hb] at h
      cases product_number h
      refine ⟨[(Y.dim P S, x), (0, y)], .cons .measure (.cons amounts .nil), ?_⟩
      have computed := Computed.product (a := Y.dim P S) (x := x) (b := 0) (y := y)
      rw [add_zero] at computed
      rw [into_dim into]
      exact computed
    · change apply δ .divide [amount .number x, base (amount a y)] = _ at h
      rw [hb] at h
      obtain ⟨nonzero, rfl⟩ := quotient_number h
      refine ⟨[(Y.dim P S, x), (0, y)], .cons .measure (.cons amounts .nil), ?_⟩
      have computed := Computed.quotient (a := Y.dim P S) (x := x) (b := 0) nonzero
      rw [sub_zero] at computed
      rw [into_dim into]
      exact computed
  | scaledLeft ha hk into _ =>
    obtain ⟨w, u, rfl, hw, hu⟩ := two_values items
    obtain ⟨x, Y, W, rfl, rfl⟩ := dimensioned_value ha hu
    obtain ⟨a, y, rfl, hb, amounts⟩ := scalar hk hw
    change apply δ .multiply [base (amount a y), amount .number x] = _ at h
    rw [hb] at h
    cases product_number h
    refine ⟨[(0, y), (Y.dim P S, x)], .cons amounts (.cons .measure .nil), ?_⟩
    have computed := Computed.product (a := 0) (x := y) (b := Y.dim P S) (y := x)
    rw [zero_add] at computed
    rw [into_dim into]
    exact computed
  | product ha hb into =>
    obtain ⟨u, w, rfl, hu, hw⟩ := two_values items
    obtain ⟨x, Y, W, rfl, rfl⟩ := dimensioned_value ha hu
    obtain ⟨y, Z, W', rfl, rfl⟩ := dimensioned_value hb hw
    change apply δ .multiply [amount .number x, amount .number y] = _ at h
    cases product_number h
    refine ⟨[(Y.dim P S, x), (Z.dim P S, y)], .cons .measure (.cons .measure .nil), ?_⟩
    rw [into_dim into]
    exact .product
  | quotient ha hb into =>
    obtain ⟨u, w, rfl, hu, hw⟩ := two_values items
    obtain ⟨x, Y, W, rfl, rfl⟩ := dimensioned_value ha hu
    obtain ⟨y, Z, W', rfl, rfl⟩ := dimensioned_value hb hw
    change apply δ .divide [amount .number x, amount .number y] = _ at h
    obtain ⟨nonzero, rfl⟩ := quotient_number h
    refine ⟨[(Y.dim P S, x), (Z.dim P S, y)], .cons .measure (.cons .measure .nil), ?_⟩
    rw [into_dim into]
    exact .quotient nonzero
  | reciprocal hb into =>
    obtain ⟨u, w, rfl, hu, hw⟩ := two_values items
    cases hu with
    | @number _ _ x =>
      obtain ⟨y, Z, W', rfl, rfl⟩ := dimensioned_value hb hw
      change apply δ .divide [amount .number x, amount .number y] = _ at h
      obtain ⟨nonzero, rfl⟩ := quotient_number h
      refine ⟨[(0, x), (Z.dim P S, y)], .cons .number (.cons .measure .nil), ?_⟩
      have computed := Computed.quotient (a := 0) (x := x) (b := Z.dim P S) nonzero
      rw [zero_sub] at computed
      rw [into_dim into]
      exact computed
  | @power _ _ _ _ _ n ha into =>
    obtain ⟨u, w, rfl, hu, hw⟩ := two_values items
    obtain ⟨x, Y, W, rfl, rfl⟩ := dimensioned_value ha hu
    cases literal _ n rfl _ _ rfl
    change apply δ .power [.number x, .number n] = _ at h
    have defined := power_defined h
    cases power_number h
    refine ⟨[(Y.dim P S, x), (0, (n : ℚ))], .cons .measure (.cons .number .nil), ?_⟩
    rw [into_dim into]
    exact .power defined
  | spanDuration => simp [Scaling] at scaling
  | spanCalendar => simp [Scaling] at scaling

/-- The second operand of a power with a literal exponent has that exponent as its value. -/
theorem literal_value {Φ : Frame} {es : List Term} {vs : List Value}
    (h : List.Forall₂ (fun e v => Evaluates P σ Φ e (.value v)) es vs) :
    ∀ x (n : Int), es = [x, .number n] → ∀ u w, vs = [u, w] → w = .number n := by
  rintro x n rfl u w rfl
  cases h with
  | cons _ h =>
    cases h with
    | cons h _ =>
      cases h
      rfl

/-! ## The owners of a sum -/

/-- The owner that a descriptor names for a family is among the owners that are taken. -/
theorem taken_named {Φ : Frame} {vs : List Value} {G : Nat} {ω : Term} :
    ∀ {η : List (Nat × Taken Term)} {W : List (Nat × Thunk)}, Φ.taken vs η = some W →
      (G, Taken.named ω) ∈ η → (G, Thunk.term Φ ω) ∈ W
  | [], _, _, m => by cases m
  | (H, .operand j) :: η, W, h, m => by
    simp only [Frame.taken, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨_, _, W', h, rfl⟩ := h
    rcases List.mem_cons.mp m with e | m
    · cases e
    · exact List.mem_cons_of_mem _ (taken_named h m)
  | (H, .named ω') :: η, W, h, m => by
    simp only [Frame.taken, Option.map_eq_some_iff] at h
    obtain ⟨W', h, rfl⟩ := h
    rcases List.mem_cons.mp m with e | m
    · cases e
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (taken_named h m)
  | (H, .several) :: η, W, h, m => by
    rcases List.mem_cons.mp m with e | m
    · cases e
    · exact taken_named (η := η) (by simpa only [Frame.taken] using h) m

/-- The owners that are taken without operands are those that the descriptor names. -/
theorem named_owners {Φ : Frame} {η : List (Nat × Taken Term)} {W : List (Nat × Thunk)}
    (h : Φ.taken [] η = some W) (ascending : (η.map (·.1)).Pairwise (· < ·)) (G : Nat)
    (ℓ : Thunk) : ownerOf W G = some ℓ ↔ ∃ ω, (G, Taken.named ω) ∈ η ∧ ℓ = .term Φ ω := by
  constructor
  · intro found
    rcases taken_from h _ (ownerOf_mem found) with ⟨j, -, e⟩ | named
    · cases e
    · exact named
  · rintro ⟨ω, named, rfl⟩
    exact ownerOf_some (ascending.sublist (taken_keys h)) (taken_named h named)

/-! ## Requests -/

/-- The units of an item are usable units of the type that it has the shape of. -/
theorem item_units {g : GivenItem} {E : Base} (h : ItemShape P g E) : ∀ u ∈ g.units,
    ∃ m, E.measured = some m ∧ u ∈ m.units ∧ Usable P m.family u m.origins := by
  induction h with
  | magnitude _ hu usable =>
    intro u hu'
    cases List.mem_singleton.mp hu'
    exact ⟨_, rfl, hu, usable⟩
  | @range _ _ R _ _ iha ihb =>
    intro u hu
    have ends : ∀ m, (EndType.base R).measured = some m →
        (Base.range R).measured = some m := by
      intro m h
      cases R with
      | scalar => cases h
      | measure => exact h
    rcases List.mem_append.mp hu with hu | hu
    · obtain ⟨m, hm, rest⟩ := iha u hu
      exact ⟨m, ends m hm, rest⟩
    · obtain ⟨m, hm, rest⟩ := ihb u hu
      exact ⟨m, ends m hm, rest⟩
  | boolean => intro u hu; cases hu
  | number => intro u hu; cases hu
  | ratio => intro u hu; cases hu
  | text => intro u hu; cases hu
  | date => intro u hu; cases hu
  | time => intro u hu; cases hu

theorem shape_units {g : Given} {T : Ty} (h : Shape P g T) : ∀ u ∈ g.units,
    ∃ m, T.base.measured = some m ∧ u ∈ m.units ∧ Usable P m.family u m.origins := by
  cases h with
  | item hi => exact item_units hi
  | list _ _ _ hi =>
    intro u hu
    obtain ⟨x, hx, hu⟩ := List.mem_flatMap.mp hu
    exact item_units (hi x hx) u hu
  | rows => intro u hu; cases hu

end MeaningOwners

open MeaningTypes MeaningOwners

variable {P : Program} {S : Signature} {σ : Request}

/-- A measure that a value of a type has, under lists and ranges too, is of the family of the type,
or for an intermediate of its dimension. -/
theorem measures_of_type : MeasuresOfType P S σ := by
  intro hP hσ Φ v u T X W hv hy hm
  exact measure_of hm (yields_item hP hσ (has_typed hP hσ hv) hy hm)

/-- A measure of a type is of its family, and its owners are as its origins say. -/
theorem owners_known : OwnersKnown P S σ := by
  intro hP hσ Φ v u T m X W hv hT hy hm
  obtain ⟨q, h⟩ := measure_end hm (yields_item hP hσ (has_typed hP hσ hv) hy hm) hT
  cases h with
  | measure ds _ reached typed declared among owned =>
    refine ⟨rfl, fun G => ⟨owned_spec (owned G), fun ℓ hℓ => ?_⟩⟩
    have mem := ownerOf_mem hℓ
    refine ⟨reached _ mem, fun w hw => ?_⟩
    obtain ⟨i, e, hi, hd⟩ := forced_instance hP hσ (typed _ mem) hw
    exact ⟨i, e, hi, declared _ mem _ hd, fun π ds' e => among _ mem π ds' e hd⟩

/-- The owners of an intermediate are as its origins say. -/
theorem intermediate_owners_known : IntermediateOwnersKnown P S σ := by
  intro hP hσ Φ q X W d O hv G
  cases item_of (has_typed hP hσ hv) with
  | intermediate ds _ typed owners among owned =>
    refine ⟨owned_spec (owned G), fun ℓ hℓ w hw => ?_⟩
    have mem := ownerOf_mem hℓ
    obtain ⟨i, e, hi, hd⟩ := forced_instance hP hσ (typed _ mem) hw
    exact ⟨i, e, hi, owners _ mem _ hd, fun π ds' e => among _ mem π ds' e hd⟩

/-- A primitive names an owner only for a family that no operand's type has an owner for. Every
owner of a value that it gives is that of the operand that the descriptor names, or the one that it
names a term for. -/
theorem keeps_owner : KeepsOwner P S σ := by
  intro hP hσ Φ Γ op es X η T ht
  refine ⟨fun G ω hω => ?_, fun q Y W G ℓ he hℓ => ?_⟩
  · cases ht.typed with
    | fits hr _ _ _ =>
      cases hr with
      | measured hts row ho _ =>
        exact ⟨_, _, hts, row, fun E hE => ho.named G ω hω E hE⟩
  cases ht.typed with
  | fits hr _ _ _ =>
    cases hr with
    | @measured _ _ _ Es _ _ _ _ hts _ ho _ =>
      cases he with
      | measured hw hs =>
        obtain ⟨vs, rfl, hv⟩ := strict_value hs
        have evaluated := walked hw
        have items := operand_values hP hσ (frame_strict ht.frame) hts
          (fun e m => native_part ht.native (List.mem_append_right _ m)) evaluated
        obtain ⟨W', q', taken, -, e⟩ := wrapped_value hv
        cases e
        -- What an operand that has an owner for the family says of it.
        have owner : ∀ e' ∈ es, ∀ q'' Y'' W'',
            Evaluates P σ Φ e' (.value (.measure q'' Y'' W'')) →
            ∃ E, ItemT P S σ .strict ⊤ Φ (.measure q'' Y'' W'') E ∧ E ∈ Es := by
          intro e' he' q'' Y'' W'' hev
          obtain ⟨u, hu, h⟩ := right_of evaluated e' he'
          cases hev.unique h
          obtain ⟨E, hE, typed⟩ := right_of items _ hu
          exact ⟨E, typed, hE⟩
        rcases taken_from taken _ (ownerOf_mem hℓ) with ⟨j, hj, e⟩ | ⟨ω, hω, e⟩
        · refine .inl ?_
          obtain ⟨u, hu, e⟩ := Option.bind_eq_some_iff.mp e
          obtain ⟨a, ha, haj⟩ : ∃ a, es[j]? = some a ∧ Evaluates P σ Φ a (.value u) := by
            obtain ⟨hjv, rfl⟩ := List.getElem?_eq_some_iff.mp hu
            have hje : j < es.length := evaluated.length_eq ▸ hjv
            exact ⟨es[j], List.getElem?_eq_getElem hje, evaluated.get hje hjv⟩
          cases u with
          | measure q'' Y'' W'' =>
            refine ⟨j, a, q'', Y'', W'', hj, ha, haj, e, ?_⟩
            intro e' he' q₂ Y₂ W₂ ℓ' hev hℓ' o
            obtain ⟨π, ds, -, -, all⟩ := ho.operand G j hj
            have follows : ∀ e' ∈ es, ∀ q Y W ℓ,
                Evaluates P σ Φ e' (.value (.measure q Y W)) → ownerOf W G = some ℓ →
                ∀ o, Forces P σ ℓ o ↔ Evaluates P σ Φ π.term o := by
              intro e' he' q Y W ℓ hev hℓ
              obtain ⟨E, typed, hE⟩ := owner e' he' q Y W hev
              obtain ⟨has, outcomes⟩ := value_owner typed (G := G) (ℓ := ℓ) hℓ
              obtain ⟨ds', one, -⟩ := all E hE has
              exact outcomes π ds' one
            exact (follows e' he' _ _ _ _ hev hℓ' o).trans
              (follows a (List.mem_of_getElem? ha) _ _ _ _ haj e o).symm
          | boolean => cases e
          | number => cases e
          | ratio => cases e
          | «instance» => cases e
          | list => cases e
          | text => cases e
          | date => cases e
          | time => cases e
          | range => cases e
          | index => cases e
        · refine .inr ⟨ω, hω, e, fun e' he' q'' Y'' W'' hev => ?_⟩
          obtain ⟨E, typed, hE⟩ := owner e' he' q'' Y'' W'' hev
          cases found : ownerOf W'' G with
          | none => rfl
          | some ℓ' =>
            exact absurd (ho.named G ω hω E hE) (value_owner typed (G := G) (ℓ := ℓ') found).1

/-- A sum of measures takes the owners that it names, and never another in place of one that an
addend has. -/
theorem sum_keeps_owner : SumKeepsOwner P S σ := by
  intro hP hσ Φ Γ F η e b T ht
  have hne : Native P Γ.definition e := native_part ht.native (by simp [Term.parts])
  have hnb : Native P Γ.definition b := native_part ht.native (by simp [Term.parts])
  cases ht.typed with
  | fits htype formed _ _ =>
    cases htype with
    | @total _ _ _ _ _ E n U O' O defined he hb sums named =>
      refine ⟨fun G ω hω => ?_, fun q Y W hv => ?_⟩
      · obtain ⟨π, ds, one, spells, -⟩ := origin_some (named G ω hω)
        refine ⟨π, E, n, U, O', spells, he, hb, ?_⟩
        rcases sums.named G ω π ds hω one with h | h
        · exact .inl h
        · exact .inr h
      cases hv with
      | noAddends _ none => exact absurd rfl (none _)
      | total _ _ hs =>
        obtain ⟨vs, -, happ⟩ := strict_value hs
        obtain ⟨W', taken, sum⟩ := Option.bind_eq_some_iff.mp happ
        have same : W' = W := by
          unfold measured at sum
          split at sum <;> cases sum
          rfl
        subst same
        have owners := named_owners taken sums.ascending
        refine ⟨owners, fun ls k q' Y' W'' G ℓ' hls hk hbody hℓ' => ?_⟩
        have frame := frame_strict ht.frame
        obtain ⟨ls', same, -, elements⟩ :=
          list_of (sound hP hσ hls _ _ _ _ ⟨frame, he, hne⟩ _ rfl)
        cases same
        have extended := frame_extend frame defined (wellFormed he).1 (elements k hk)
        have addend := item_of (sound hP hσ hbody _ _ _ _ ⟨extended, hb, hnb⟩ _ rfl)
        cases addend with
        | measure _ _ _ _ _ _ owned =>
          have owned := owned G
          by_cases listed : G ∈ η.map (·.1)
          swap
          · change OwnedT P σ _ _ (O' G) _ at owned
            rw [(sums.absent G listed).1, hℓ'] at owned
            cases owned
          obtain ⟨⟨H, taking⟩, mem, rfl⟩ := List.mem_map.mp listed
          cases taking with
          | operand j => exact absurd mem (sums.operand _ j)
          | several =>
            refine .inr ⟨?_, mem⟩
            cases found : ownerOf W' H with
            | none => rfl
            | some ℓ =>
              obtain ⟨ω, hω, -⟩ := (owners H ℓ).mp found
              cases pair_unique sums.ascending mem hω
          | named ω =>
            refine .inl ⟨_, (owners H _).mpr ⟨ω, mem, rfl⟩, fun o => ?_⟩
            obtain ⟨π, ds, one, spells, -⟩ := origin_some (named H ω mem)
            rcases sums.named H ω π ds mem one with none | ⟨ds', path⟩
            · change OwnedT P σ _ _ (O' H) _ at owned
              rw [none, hℓ'] at owned
              cases owned
            change OwnedT P σ _ _ (O' H) _ at owned
            rw [path, hℓ'] at owned
            obtain ⟨_, same, has⟩ := owned
            cases same
            have measure : MeasureIn P Γ ⟨F, U, O⟩ := formed
            have root := measure.origins H
            change OriginIn P Γ H _ (O H) at root
            rw [one] at root
            have below : ∀ j, π.root = .binder j → j < Γ.binders.length := fun j e => by
              have inside := root.1
              rw [e] at inside
              exact inside
            have trusted : Trusts (deeper .strict ⊤ Γ.binders.length) π.root := fun j e =>
              lt_min (ENat.natCast_lt_top j) (by exact_mod_cast below j e)
            rw [has trusted o, path_like (extend_inst Φ k) fun j e =>
              extend_bound Φ k (frame_bound frame ▸ below j e), ← path_spells spells]
            exact ⟨.term, fun h => by cases h with | term h => exact h⟩

/-- The measures that a term of one family reads are of one family, or intermediates of one
dimension. -/
theorem one_family : OneFamily P S σ := by
  intro hP hσ Φ Γ t T o rs ht takes hr
  obtain ⟨rule, derived⟩ := hr
  have frame := frame_strict ht.frame
  suffices H : ∃ X : MeasureOf,
      (∀ e G u, t = .magnitude e G u →
        X = .family G ∨ X = .dimension (dimension P S G)) ∧
      (∀ G η e b, t = .total G η e b → X = .family G) ∧
      (∀ op es Y η, t = .measured op es Y η → X = Y) ∧ AllSites (Reading P σ X) rs by
    obtain ⟨X, h1, h2, h3, h4⟩ := H
    refine ⟨X, h1, h2, h3, fun r hr v Y W e hm => h4 r hr v Y W ?_ hm⟩
    exact e ▸ derived r hr
  cases ht.typed with
  | fits htype _ _ _ =>
    cases t with
    | primitive op es =>
      obtain ⟨X, uniform⟩ := primitive_uniform htype takes
      refine ⟨X, fun _ _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h),
        fun _ _ _ _ h => (nomatch h), ?_⟩
      cases rule with
      | primitive h =>
        exact strictly_sites h (uniform_reading hP hσ frame uniform
          fun e he => native_part ht.native he)
    | measured op es X η =>
      refine ⟨X, fun _ _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h),
        fun _ _ _ _ h => by cases h; rfl, ?_⟩
      cases rule with
      | measured h =>
        exact strictly_sites h (uniform_reading hP hσ frame (measured_uniform htype takes)
          fun e m => native_part ht.native (List.mem_append_right _ m))
    | magnitude e F u =>
      have hne : Native P Γ.definition e := native_part ht.native (by simp [Term.parts])
      obtain ⟨E, X, he, family, measures⟩ : ∃ E X, HasType P S Γ e (.item E) ∧
          (X = .family F ∨ X = .dimension (dimension P S F)) ∧
          ∀ Y, E.measureOf = some Y → Y = X := by
        cases htype with
        | magnitude he =>
          exact ⟨_, .family F, he, .inl rfl, fun _ h => (Option.some.inj h).symm⟩
        | magnitudeIntermediate he _ hd =>
          exact ⟨_, .dimension (dimension P S F), he, .inr rfl,
            fun _ h => hd ▸ (Option.some.inj h).symm⟩
      refine ⟨X, fun _ _ _ h => by cases h; exact family, fun _ _ _ _ h => (nomatch h),
        fun _ _ _ _ h => (nomatch h), fun r hr => ?_⟩
      have operand : Reading P σ X (.term Φ e) :=
        reading hP hσ ⟨frame, he, hne⟩ fun _ h => by
          cases h
          exact measures
      rcases scales_read.2.1 Φ e F u o rs ⟨rule, derived⟩ r hr with
        site | ⟨q, Y, W, hev, sizing⟩
      · rw [site]
        exact operand
      · exact sizing_reading hP hσ (item_owners (operand_value hP hσ frame he hne hev)) sizing
    | total F η e b =>
      refine ⟨.family F, fun _ _ _ h => (nomatch h), fun _ _ _ _ h => by cases h; rfl,
        fun _ _ _ _ h => (nomatch h), ?_⟩
      have hne : Native P Γ.definition e := native_part ht.native (by simp [Term.parts])
      have hnb : Native P Γ.definition b := native_part ht.native (by simp [Term.parts])
      cases htype with
      | total hd he hb _ _ =>
        cases rule with
        | total hh =>
          exact bodies_reading hP hσ (f := fun _ => summed P.precision Φ F η) frame hd he hb
            hne hnb (fun _ h => (Option.some.inj h).symm) hh derived fun _ _ _ h => h
    | each op e b =>
      have hne : Native P Γ.definition e := native_part ht.native (by simp [Term.parts])
      have hnb : Native P Γ.definition b := native_part ht.native (by simp [Term.parts])
      obtain ⟨E, n, E', X, hd, he, hb, measures⟩ : ∃ E n E' X, Γ.definition ≠ none ∧
          HasType P S Γ e (.list E n) ∧ HasType P S (Γ.bind E) b (.item E') ∧
          ∀ Y, E'.measureOf = some Y → Y = X := by
        cases htype with
        | sort hd he hb => exact ⟨_, _, _, .family 0, hd, he, hb, fun _ h => (nomatch h)⟩
        | sortMeasure hd he hb =>
          exact ⟨_, _, _, _, hd, he, hb, fun _ h => (Option.some.inj h).symm⟩
        | sum hd he hb => exact ⟨_, _, _, .family 0, hd, he, hb, fun _ h => (nomatch h)⟩
        | map => exact takes.elim
        | filter => exact takes.elim
        | quantifier => exact takes.elim
        | find => exact takes.elim
        | product => exact takes.elim
        | unique => exact takes.elim
        | index => exact takes.elim
      refine ⟨X, fun _ _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h),
        fun _ _ _ _ h => (nomatch h), ?_⟩
      cases rule with
      | each hh =>
        refine bodies_reading hP hσ (f := fun ls => collect P.precision op ls) frame hd he hb
          hne hnb measures hh derived ?_
        rintro v o rs ⟨ls, rfl, h⟩
        refine ⟨ls, rfl, ?_⟩
        cases h with
        | map => exact takes.elim
        | collect _ h => exact h
        | find => exact takes.elim
        | quantifier => exact takes.elim
    | boolean => exact takes.elim
    | number => exact takes.elim
    | ratio => exact takes.elim
    | text => exact takes.elim
    | date => exact takes.elim
    | time => exact takes.elim
    | «instant» => exact takes.elim
    | self => exact takes.elim
    | parameter => exact takes.elim
    | result => exact takes.elim
    | binder => exact takes.elim
    | implicit => exact takes.elim
    | project => exact takes.elim
    | apply => exact takes.elim
    | junction => exact takes.elim
    | choose => exact takes.elim
    | veto => exact takes.elim
    | isVeto => exact takes.elim
    | list => exact takes.elim
    | «end» => exact takes.elim
    | quantity => exact takes.elim

/-- The ends of a range are of one family, also of one in a list. -/
theorem range_family : RangeFamily P S σ := by
  intro hP hσ Φ v T a b X Y W W' hv hy ha hb
  have lower := measures_of_type hP hσ Φ v _ T X W hv hy (.lower ha)
  have upper := measures_of_type hP hσ Φ v _ T Y W' hv hy (.upper hb)
  exact Option.some.inj (lower.symm.trans upper)

/-- `entry` reads every measure of its key in the family that its type gives the part. -/
theorem entry_family : EntryFamily P S σ := by
  intro hP hσ Φ Γ e es ds parts n o rs ht hr j a v ha hmem
  have evaluated : Evaluates P σ Φ a (.value v) := (hr.2 _ hmem).evaluates
  cases ht.typed with
  | fits htype _ fits _ =>
    cases htype with
    | plain _ _ table => exact absurd rfl (table_indices table).1
    | measuredPlain _ row => cases row with
      | comparison hc => simp [Comparison] at hc
      | comparisonIntermediate hc => simp [Comparison] at hc
    | entry _ hts hk =>
      have same : FamilyAt parts j v := by
        have key := family_at hP hσ (frame_strict ht.frame) hts hk
          (fun _ _ _ h m => part_family h m)
          (fun x hx => native_part ht.native (List.mem_cons_of_mem _ hx)) ha evaluated
        cases fits with
        | item fits => cases fits <;> exact key
      exact same

/-- `lookup` reads every measure of its key in the family that the type of the index gives the
part. -/
theorem lookup_family : LookupFamily P S σ := by
  intro hP hσ Φ Γ e es T o rs ht hr
  cases ht.typed with
  | fits htype _ _ _ =>
    cases htype with
    | plain _ _ table => exact absurd rfl (table_indices table).2
    | measuredPlain _ row => cases row with
      | comparison hc => simp [Comparison] at hc
      | comparisonIntermediate hc => simp [Comparison] at hc
    | lookup he hts hk =>
      refine ⟨_, _, _, he, fun j a v ha hmem => ?_⟩
      exact family_at hP hσ (frame_strict ht.frame) hts hk
        (fun _ _ _ h m => key_family h m)
        (fun x hx => native_part ht.native (List.mem_cons_of_mem _ hx)) ha
        (hr.2 _ hmem).evaluates

/-- A product, quotient or power with a measure operand has the computed dimension and the exact
base magnitude. -/
theorem products_exact : ProductsExact P S σ := by
  intro hP hσ Φ Γ t T op es vs v ht primitive scaling evaluated measure he
  have frame := frame_strict ht.frame
  have literal := literal_value evaluated
  -- The values that an evaluation of the operands finds are these.
  have same : ∀ {ws : List Value}, Walks P σ (es.map fun e => (Φ, e)) (ws.map .value) →
      ws = vs := by
    intro ws h
    have unique : ∀ {es : List Term} {ws vs : List Value},
        List.Forall₂ (fun e v => Evaluates P σ Φ e (.value v)) es ws →
        List.Forall₂ (fun e v => Evaluates P σ Φ e (.value v)) es vs → ws = vs := by
      intro es ws vs h
      induction h generalizing vs with
      | nil => intro h; cases h; rfl
      | cons h _ ih =>
        intro h'
        cases h' with
        | cons h' hs =>
          cases h.unique h'
          rw [ih hs]
    exact unique (walked h) evaluated
  rcases primitive with rfl | ⟨X, η, rfl⟩
  · cases he with
    | primitive hw hs =>
      obtain ⟨ws, rfl, happ⟩ := strict_value hs
      cases same hw
      cases ht.typed with
      | fits htype _ _ _ =>
        have natives : ∀ e ∈ es, Native P Γ.definition e := fun e he => native_part ht.native he
        cases htype with
        | plain _ hts table =>
          have items := operand_values hP hσ frame hts natives evaluated
          obtain ⟨q, X, W, mem⟩ := measure
          obtain ⟨E, hE, typed⟩ := right_of items _ mem
          have none := table_unmeasured table E hE
          rw [measure_of (.measure) typed] at none
          cases none
        | measuredPlain hts row =>
          have items := operand_values hP hσ frame hts natives evaluated
          obtain ⟨q, ⟨amounts, h1, h2⟩, rfl⟩ := plain_exact row scaling items literal happ
          exact ⟨amounts, 0, q, h1, h2, fun _ => rfl, fun h => absurd rfl h⟩
        | range => simp [Scaling] at scaling
        | lower => simp [Scaling] at scaling
        | upper => simp [Scaling] at scaling
        | member => simp [Scaling] at scaling
        | memberMeasure => simp [Scaling] at scaling
        | append => simp [Scaling] at scaling
        | top => simp [Scaling] at scaling
        | entry => simp [Scaling] at scaling
        | lookup => simp [Scaling] at scaling
  · cases he with
    | measured hw hs =>
      obtain ⟨ws, rfl, happ⟩ := strict_value hs
      cases same hw
      obtain ⟨W, q, -, number, rfl⟩ := wrapped_value happ
      cases ht.typed with
      | fits htype formed _ _ =>
        cases htype with
        | measured hts row _ _ =>
          have items := operand_values hP hσ frame hts
            (fun e m => native_part ht.native (List.mem_append_right _ m)) evaluated
          obtain ⟨amounts, h1, h2⟩ := measure_exact row scaling items literal number
          have nonempty := result_dimension hP formed
          exact ⟨amounts, _, q, h1, h2, fun h => absurd h nonempty,
            fun _ => ⟨X, W, rfl, rfl⟩⟩

/-- Every scale that is demanded is there. -/
theorem scales_found : ScalesFound P S σ := by
  intro hP hσ
  refine ⟨?_, ?_, ?_⟩
  · intro Φ Γ n F u ω T ht
    cases ht.typed with
    | fits htype formed _ _ =>
      have value := quantity_sizes (frame_strict ht.frame) htype formed 0
      cases htype with
      | @quantity _ _ _ _ U _ O _ hu ascending sized origins _ =>
        refine measure_scale (m := ⟨F, U, O⟩) hP hσ (item_of value) hu
          (MeasureIn.units formed u hu) fun G hG => ?_
        obtain ⟨⟨H, t⟩, mem, rfl⟩ := List.mem_map.mp (sized G hG)
        have origin := origins H
        rw [ownerOf_some ascending (a := t) mem] at origin
        obtain ⟨π, ds, one, -, -⟩ := origin_some origin
        exact ⟨π, ds, one⟩
  · intro Φ Γ e F u q X W T ht he
    have hne : Native P Γ.definition e := native_part ht.native (by simp [Term.parts])
    cases ht.typed with
    | fits htype _ _ _ =>
      cases htype with
      | @magnitude _ _ _ _ U O hte hu usable _ =>
        have value := operand_value hP hσ (frame_strict ht.frame) hte hne he
        cases value with
        | measure ds a r typed declared among owned =>
          have formed : MeasureIn P Γ ⟨F, U, O⟩ := wellFormed hte
          exact ⟨.inl rfl, measure_scale (m := ⟨F, U, O⟩) hP hσ
            (ItemT.measure (q := q) ds a r typed declared among owned) hu (formed.units u hu)
            usable⟩
      | magnitudeIntermediate hte unit dim usable _ =>
        have value := operand_value hP hσ (frame_strict ht.frame) hte hne he
        cases value with
        | intermediate ds _ typed _ among owned =>
          refine ⟨.inr (congrArg _ dim), has_scale unit fun G hG => ?_⟩
          obtain ⟨π, definitions, one, declares⟩ := usable G hG
          have owned := owned G
          rw [one] at owned
          obtain ⟨ℓ, hℓ, -⟩ := owned
          have mem := ownerOf_mem hℓ
          refine ⟨ℓ, hℓ, fun w hw => ?_⟩
          obtain ⟨i, e, -, hd⟩ := forced_instance hP hσ (typed _ mem) hw
          exact ⟨i, e, fun v hv =>
            (declares _ (among _ mem π definitions one hd)).2 v hv⟩
  · intro i D x p g F ω hi hD hp harg hg hm u hu
    have instanced : InstT P S σ .strict i := .spec rfl hi
    obtain ⟨m, measured, rfl, sizes⟩ := parameter_sizes hP instanced hD hp hm
    have shape := shaped hσ hg (constrained instanced hD hp harg) fun e => by
      subst e
      cases hu
    obtain ⟨m', hm', hum, usable⟩ := shape_units shape u hu
    cases measured.symm.trans hm'
    have formed : MeasureIn P (.of i.definition) m := measured_in
      (base_in ((hP.definitions _ D hD).parameters x p hp).wellFormed) measured
    exact measure_scale hP hσ (sizes 0) hum (formed.units u hum) usable

end Lemma.Meaning
