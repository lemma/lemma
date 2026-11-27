import Proofs.Derivations
import Proofs.Meaning
import Proofs.MeaningTrust

/-! What the soundness of the types (`CORE.md` 4, 6 and 12, theorem 1) rests on: types in other
frames, the bindings of implicit parameters, operators on typed values, and the limits of values.
Typing here is the trusted typing of `Proofs.MeaningTrust`. -/

namespace Lemma.Meaning

namespace MeaningTypes

variable {P : Program} {S : Signature} {σ : Request} {μ : Mode} {τ τ' : ℕ∞}

/-! ## Paths in frames -/

/-- What every outcome of a term is of another, a projection of it has of the projection. -/
theorem carries_project {Φ' Φ : Frame} {s t : Term} {label : Nat}
    (h : ∀ o, Evaluates P σ Φ' s o → Evaluates P σ Φ t o) (o : Outcome)
    (ho : Evaluates P σ Φ' (.project s label) o) : Evaluates P σ Φ (.project t label) o := by
  cases ho with
  | project he hD ht ho => exact .project (h _ he) hD ht ho
  | noInstance he hn => exact .noInstance (h _ he) hn

theorem same_labels {Φ' Φ : Frame} : ∀ {labels : List Nat} {s t : Term},
    (∀ o, Evaluates P σ Φ' s o ↔ Evaluates P σ Φ t o) → ∀ o,
      Evaluates P σ Φ' (labels.foldl .project s) o ↔ Evaluates P σ Φ (labels.foldl .project t) o
  | [], _, _, h, o => h o
  | label :: labels, s, t, h, o =>
    same_labels (labels := labels) (s := .project s label) (t := .project t label)
      (fun o => ⟨carries_project (fun o => (h o).mp) o, carries_project (fun o => (h o).mpr) o⟩) o

theorem root_carries {Φ' Φ : Frame} {r : Root} (hi : Φ'.inst = Φ.inst)
    (hb : ∀ k, r = .binder k → Φ'.bound[k]? = Φ.bound[k]?) (o : Outcome)
    (h : Evaluates P σ Φ' r.term o) : Evaluates P σ Φ r.term o := by
  cases r with
  | self => cases h with | self h => exact .self (hi ▸ h)
  | parameter x => cases h with | parameter h hD hp hg hf => exact .parameter (hi ▸ h) hD hp hg hf
  | result r => cases h with | result h hD hp hg => exact .result (hi ▸ h) hD hp hg
  | binder k => cases h with | binder h hf => exact .binder (hb k rfl ▸ h) hf

/-- A path has the same outcomes in a frame of the same instance that binds its variable alike. -/
theorem path_like {Φ' Φ : Frame} {π : Path} (hi : Φ'.inst = Φ.inst)
    (hb : ∀ k, π.root = .binder k → Φ'.bound[k]? = Φ.bound[k]?) (o : Outcome) :
    Evaluates P σ Φ' π.term o ↔ Evaluates P σ Φ π.term o :=
  same_labels (fun o => ⟨root_carries hi hb o,
    root_carries hi.symm (fun k h => (hb k h).symm) o⟩) o

theorem path_spells : ∀ {t : Term} {π : Path}, t.path = some π → t = π.term
  | .self, _, h => by cases h; rfl
  | .parameter _, _, h => by cases h; rfl
  | .result _, _, h => by cases h; rfl
  | .binder _, _, h => by cases h; rfl
  | .project e label, π, h => by
    simp only [Term.path, Option.map_eq_some_iff] at h
    obtain ⟨ρ, hρ, rfl⟩ := h
    rw [path_spells hρ]
    simp [Path.term]
  | .boolean _, _, h | .number _, _, h | .ratio _, _, h | .text _, _, h | .date _ _, _, h
  | .time _ _, _, h | .instant, _, h | .primitive _ _, _, h | .junction _ _, _, h
  | .choose _ _, _, h | .veto _, _, h | .isVeto _, _, h | .apply _ _ _ _, _, h
  | .implicit _, _, h | .list _, _, h | .each _ _ _, _, h | .end _ _, _, h
  | .quantity _ _ _ _, _, h | .magnitude _ _ _, _, h | .measured _ _ _ _, _, h
  | .total _ _ _ _, _, h => by cases h

/-! ## Subsumption -/

theorem origin_fits_refl (o : Origin) : o.Fits o := by
  cases o with
  | none => exact .none
  | one => exact .one (Finset.Subset.refl _)
  | several => exact .several

theorem measure_fits_refl (m : MeasureType) : m.Fits m :=
  ⟨rfl, Finset.Subset.refl _, fun _ => origin_fits_refl _⟩

theorem origin_fits_trans {a b c : Origin} (h : a.Fits b) (h' : b.Fits c) : a.Fits c := by
  cases h' with
  | none => exact h
  | several => exact .several
  | one s' => cases h with | one s => exact .one (s.trans s')

theorem measure_fits_trans {a b c : MeasureType} (h : a.Fits b) (h' : b.Fits c) : a.Fits c :=
  ⟨h.family.trans h'.family, h'.units.trans h.units,
    fun G => origin_fits_trans (h.origins G) (h'.origins G)⟩

theorem base_fits_trans {a b c : Base} (h : a.Fits b) (h' : b.Fits c) : a.Fits c := by
  cases h' with
  | same => exact h
  | measure m' =>
    cases h with
    | same => exact .measure m'
    | measure m => exact .measure (measure_fits_trans m m')
  | range m' =>
    cases h with
    | same => exact .range m'
    | range m => exact .range (measure_fits_trans m m')
  | inst s' =>
    cases h with
    | same => exact .inst s'
    | inst s => exact .inst (s.trans s')
    | row m => exact .row (s' m)
  | row m => cases h with | same => exact .row m
  | index s' n' =>
    cases h with
    | same => exact .index s' n'
    | index s n => exact .index (s.trans s') (n.trans n')

theorem fits_refl (T : Ty) : T.Fits T := by
  cases T with
  | item => exact .item .same
  | list => exact .list .same le_rfl

theorem fits_trans {a b c : Ty} (h : a.Fits b) (h' : b.Fits c) : a.Fits c := by
  cases h' with
  | item e' => cases h with | item e => exact .item (base_fits_trans e e')
  | list e' n' => cases h with | list e n => exact .list (base_fits_trans e e') (n.trans n')

theorem weaken {Γ : Scope} {t : Term} {T T' : Ty} (h : HasType P S Γ t T) (hf : T.Fits T')
    (hw : WellFormed P S Γ T') : HasType P S Γ t T' := by
  cases h with | fits hr hw' hf' _ => exact .fits hr hw' (fits_trans hf' hf) hw

theorem wellFormed {Γ : Scope} {t : Term} {T : Ty} (h : HasType P S Γ t T) :
    WellFormed P S Γ T := by
  cases h with | fits _ _ _ hw => exact hw

theorem base_in {Γ : Scope} {T : Ty} (h : WellFormed P S Γ T) : BaseIn P S Γ T.base := by
  cases T with
  | item => exact h
  | list => exact h.1

/-- What a well-formed type says in every scope. -/
def Grounded (P : Program) : Base → Prop
  | .inst ds => DefinitionsIn P ds
  | .index ds parts _ => DefinitionsIn P ds ∧ KeyIn P parts
  | _ => True

theorem grounded {Γ : Scope} {E : Base} (h : BaseIn P S Γ E) : Grounded P E := by
  cases E with
  | inst => exact h
  | index => exact h
  | boolean => trivial
  | scalar => trivial
  | measure => trivial
  | range => trivial
  | row => trivial
  | intermediate => trivial

/-! ## Transport -/

theorem originMoves_refl (Φ : Frame) (o : Origin) : OriginMovesT P σ τ τ Φ Φ o o := by
  cases o with
  | none => exact .none
  | one => exact .one (Finset.Subset.refl _) fun t => ⟨t, fun _ => Iff.rfl⟩
  | several => exact .several

theorem measureMoves_refl (Φ : Frame) (m : MeasureType) : MeasureMovesT P σ τ τ Φ Φ m m :=
  ⟨rfl, Finset.Subset.refl _, fun _ => originMoves_refl _ _⟩

theorem baseMoves_refl (Φ : Frame) (E : Base) : BaseMovesT P σ τ τ Φ Φ E E := by
  cases E with
  | boolean => exact .boolean
  | scalar => exact .scalar
  | measure => exact .measure (measureMoves_refl _ _)
  | range R =>
    cases R with
    | scalar => exact .rangeScalar
    | measure => exact .rangeMeasure (measureMoves_refl _ _)
  | inst => exact .inst (Finset.Subset.refl _)
  | row => exact .row rfl
  | index => exact .index (Finset.Subset.refl _)
  | intermediate => exact .intermediate fun _ => originMoves_refl _ _

theorem moves_refl (Φ : Frame) (T : Ty) : MovesT P σ τ τ Φ Φ T T := by
  cases T with
  | item E => exact .item (baseMoves_refl _ _)
  | list E => exact .list (baseMoves_refl _ _)

theorem originMoves_trans {Φ₁ Φ₂ Φ₃ : Frame} {τ₁ τ₂ τ₃ : ℕ∞} {a b c : Origin}
    (h : OriginMovesT P σ τ₁ τ₂ Φ₁ Φ₂ a b) (h' : OriginMovesT P σ τ₂ τ₃ Φ₂ Φ₃ b c) :
    OriginMovesT P σ τ₁ τ₃ Φ₁ Φ₃ a c := by
  cases h' with
  | none => cases h; exact .none
  | one s' d' =>
    cases h with
    | one s d =>
      refine .one (s.trans s') fun t => ?_
      obtain ⟨t', e'⟩ := d' t
      obtain ⟨t'', e⟩ := d t'
      exact ⟨t'', fun o => (e o).trans (e' o)⟩
  | several => exact .several

theorem measureMoves_trans {Φ₁ Φ₂ Φ₃ : Frame} {τ₁ τ₂ τ₃ : ℕ∞} {a b c : MeasureType}
    (h : MeasureMovesT P σ τ₁ τ₂ Φ₁ Φ₂ a b) (h' : MeasureMovesT P σ τ₂ τ₃ Φ₂ Φ₃ b c) :
    MeasureMovesT P σ τ₁ τ₃ Φ₁ Φ₃ a c :=
  ⟨h.family.trans h'.family, h'.units.trans h.units,
    fun G => originMoves_trans (h.origins G) (h'.origins G)⟩

theorem baseMoves_trans {Φ₁ Φ₂ Φ₃ : Frame} {τ₁ τ₂ τ₃ : ℕ∞} {a b c : Base}
    (h : BaseMovesT P σ τ₁ τ₂ Φ₁ Φ₂ a b) (h' : BaseMovesT P σ τ₂ τ₃ Φ₂ Φ₃ b c) :
    BaseMovesT P σ τ₁ τ₃ Φ₁ Φ₃ a c := by
  cases h' with
  | boolean => cases h; exact .boolean
  | scalar => cases h; exact .scalar
  | measure m' => cases h with | measure m => exact .measure (measureMoves_trans m m')
  | rangeScalar => cases h; exact .rangeScalar
  | rangeMeasure m' =>
    cases h with | rangeMeasure m => exact .rangeMeasure (measureMoves_trans m m')
  | inst s' => cases h with | inst s => exact .inst (s.trans s')
  | row i' => cases h with | row i => exact .row (i.trans i')
  | index s' => cases h with | index s => exact .index (s.trans s')
  | intermediate o' =>
    cases h with
    | intermediate o => exact .intermediate fun G => originMoves_trans (o G) (o' G)

theorem moves_trans {Φ₁ Φ₂ Φ₃ : Frame} {τ₁ τ₂ τ₃ : ℕ∞} {a b c : Ty}
    (h : MovesT P σ τ₁ τ₂ Φ₁ Φ₂ a b) (h' : MovesT P σ τ₂ τ₃ Φ₂ Φ₃ b c) :
    MovesT P σ τ₁ τ₃ Φ₁ Φ₃ a c := by
  cases h' with
  | item e' => cases h with | item e => exact .item (baseMoves_trans e e')
  | list e' => cases h with | list e => exact .list (baseMoves_trans e e')

theorem originMoves_fits {Φ' Φ : Frame} {a b c : Origin} (h : OriginMovesT P σ τ' τ Φ' Φ a b)
    (h' : b.Fits c) : OriginMovesT P σ τ' τ Φ' Φ a c := by
  cases h' with
  | none => exact h
  | several => exact .several
  | one s' => cases h with | one s d => exact .one (s.trans s') d

theorem measureMoves_fits {Φ' Φ : Frame} {a b c : MeasureType}
    (h : MeasureMovesT P σ τ' τ Φ' Φ a b) (h' : b.Fits c) : MeasureMovesT P σ τ' τ Φ' Φ a c :=
  ⟨h.family.trans h'.family, h'.units.trans h.units,
    fun G => originMoves_fits (h.origins G) (h'.origins G)⟩

/-- An origin of a measure type, or of an intermediate, has the path. -/
def Mentions (E : Base) (π : Path) : Prop :=
  (∃ m G ds, E.measured = some m ∧ m.origins G = .one π ds) ∨
    ∃ d O G ds, E = .intermediate d O ∧ O G = .one π ds

/-- A type is transported between frames when its trusted paths are trusted where it comes from and
have the same outcomes there, and its row is of the same instance. -/
theorem baseMoves_of {Φ' Φ : Frame} {E : Base} (hr : ∀ d, E = .row d → Φ'.inst = Φ.inst)
    (hp : ∀ π, Mentions E π → Trusts τ π.root → Trusts τ' π.root ∧
      ∀ o, Evaluates P σ Φ' π.term o ↔ Evaluates P σ Φ π.term o) :
    BaseMovesT P σ τ' τ Φ' Φ E E := by
  have ho : ∀ o : Origin, (∀ π ds, o = .one π ds → Mentions E π) →
      OriginMovesT P σ τ' τ Φ' Φ o o := by
    intro o h
    cases o with
    | none => exact .none
    | one π ds => exact .one (Finset.Subset.refl _) (hp π (h π ds rfl))
    | several => exact .several
  have hm : ∀ m, E.measured = some m → MeasureMovesT P σ τ' τ Φ' Φ m m := fun m e =>
    ⟨rfl, Finset.Subset.refl _, fun G => ho _ fun _ ds h => .inl ⟨m, G, ds, e, h⟩⟩
  cases E with
  | boolean => exact .boolean
  | scalar => exact .scalar
  | measure m => exact .measure (hm m rfl)
  | range R =>
    cases R with
    | scalar => exact .rangeScalar
    | measure m => exact .rangeMeasure (hm m rfl)
  | inst => exact .inst (Finset.Subset.refl _)
  | row d => exact .row (hr d rfl)
  | index => exact .index (Finset.Subset.refl _)
  | intermediate d O =>
    exact .intermediate fun G => ho _ fun _ ds h => .inr ⟨d, O, G, ds, rfl, h⟩

theorem moves_of {Φ' Φ : Frame} {T : Ty} (h : BaseMovesT P σ τ' τ Φ' Φ T.base T.base) :
    MovesT P σ τ' τ Φ' Φ T T := by
  cases T with
  | item => exact .item h
  | list => exact .list h

/-- A type of the program with no row and no path says the same in every frame. -/
theorem moves_free {Φ' Φ : Frame} {T : Ty} (h : Free T) (ht : T.IsType) :
    MovesT P σ τ' τ Φ' Φ T T := by
  refine moves_of (baseMoves_of (fun d e => absurd e (h.1 d)) fun π hπ => ?_)
  rcases hπ with ⟨m, G, ds, e, e'⟩ | ⟨d, O, _, _, e, _⟩
  · exact absurd e' (h.2 m G π ds e)
  · unfold Ty.IsType at ht
    rw [e] at ht
    exact ht.elim

/-- A measure type that a well-formed type has is well formed. -/
theorem measured_in {Γ : Scope} {E : Base} {m : MeasureType} (hw : BaseIn P S Γ E)
    (h : E.measured = some m) : MeasureIn P Γ m := by
  cases E with
  | measure m' => cases h; exact hw
  | range R =>
    cases R with
    | scalar => cases h
    | measure m' => cases h; exact hw
  | boolean => cases h
  | scalar => cases h
  | inst => cases h
  | row => cases h
  | index => cases h
  | intermediate => cases h

/-- The paths of a well-formed type have roots of the scope. -/
theorem mentions_root {Γ : Scope} {E : Base} {π : Path} (hw : BaseIn P S Γ E)
    (h : Mentions E π) : RootIn P Γ π.root := by
  rcases h with ⟨m, G, ds, e, e'⟩ | ⟨d, O, G, ds, rfl, e⟩
  · have := (measured_in hw e).origins G
    rw [e'] at this
    exact this.1
  · have := IntermediateIn.origins hw G
    rw [e] at this
    exact this.1

/-- A type of the scope of a definition says the same in every frame of an instance. -/
theorem moves_inst {f : Nat} {T : Ty} {Φ' Φ : Frame} (hw : WellFormed P S (.of f) T)
    (hi : Φ'.inst = Φ.inst) : MovesT P σ τ' τ Φ' Φ T T := by
  refine moves_of (baseMoves_of (fun _ _ => hi) fun π hπ _ => ?_)
  have none : ∀ k, π.root ≠ .binder k := fun k hk => by
    have hr := mentions_root (base_in hw) hπ
    rw [hk] at hr
    exact absurd hr (by simp [RootIn, Scope.of])
  exact ⟨fun k hk => absurd hk (none k),
    path_like hi fun k hk => absurd hk (none k)⟩

/-! ## Values, thunks -/

theorem declares_mono {F : Nat} {units units' : Finset Nat} {f : Nat} (h : Declares P F units f)
    (hs : units' ⊆ units) : Declares P F units' f := ⟨h.1, fun u hu => h.2 u (hs hu)⟩

theorem dyn_mono {F G : Nat} {units units' : Finset Nat} (hs : units' ⊆ units) :
    P.dyn F units' G ⊆ P.dyn F units G :=
  Finset.biUnion_subset_biUnion_of_subset_left _ hs

theorem ownedBy_moves {Φ' Φ : Frame} {a b : Origin} {w : Option Thunk}
    (h : OwnedT P σ τ' Φ' a w) (hm : OriginMovesT P σ τ' τ Φ' Φ a b) : OwnedT P σ τ Φ b w := by
  cases hm with
  | none => exact h
  | several => trivial
  | one _ d =>
    obtain ⟨ℓ, rfl, hd⟩ := h
    refine ⟨ℓ, rfl, fun t o => ?_⟩
    obtain ⟨t', e⟩ := d t
    exact (hd t' o).trans (e o)

/-- Only a path is transported to a path. -/
theorem originMoves_one {Φ' Φ : Frame} {o : Origin} {π : Path} {ds : Finset Nat}
    (h : OriginMovesT P σ τ' τ Φ' Φ o (.one π ds)) :
    ∃ π' ds', o = .one π' ds' ∧ ds' ⊆ ds := by
  cases h with
  | one s _ => exact ⟨_, _, rfl, s⟩

/-- A thunk of an instance says the same in every frame. -/
theorem thunk_inst {Φ' Φ : Frame} {ℓ : Thunk} {ds ds' : Finset Nat}
    (h : ThunkT P S σ μ τ' Φ' ℓ (.item (.inst ds))) (hs : ds ⊆ ds') :
    ThunkT P S σ μ τ Φ ℓ (.item (.inst ds')) := by
  cases h with
  | ready _ hv =>
    cases hv with
    | item hv =>
      cases hv with
      | «instance» hi hd => exact .ready (fun _ _ => nofun) (.item (.instance hi (hs hd)))
  | term hf ht hn hm => exact .term hf ht hn (moves_trans hm (.item (.inst hs)))
  | veto hf => exact .veto hf

theorem measure_typed_moves {Φ' Φ : Frame} {v : Value} {a b : MeasureType}
    (h : ItemT P S σ μ τ' Φ' v (.measure a)) (hm : MeasureMovesT P σ τ' τ Φ' Φ a b) :
    ItemT P S σ μ τ Φ v (.measure b) := by
  cases h with
  | @measure _ _ q _ W ds ha hr ht hd hs ho =>
    have e := hm.family
    rw [e] at hr hd ⊢
    refine .measure ds ha hr (fun x hx => thunk_inst (ht x hx) (Finset.Subset.refl _))
      (fun x hx f hf => declares_mono (hd x hx f hf) (dyn_mono hm.units)) (fun x hx π among h => ?_)
      fun G => ownedBy_moves (ho G) (hm.origins G)
    have moved := hm.origins x.1
    rw [h] at moved
    obtain ⟨π', ds', e', sub⟩ := originMoves_one moved
    exact (hs x hx π' ds' e').trans sub

theorem item_moves {Φ' Φ : Frame} {v : Value} {E E' : Base} (h : ItemT P S σ μ τ' Φ' v E)
    (hm : BaseMovesT P σ τ' τ Φ' Φ E E') : ItemT P S σ μ τ Φ v E' := by
  cases hm with
  | boolean => cases h; exact .boolean
  | scalar =>
    cases h with
    | number => exact .number
    | ratio => exact .ratio
    | text => exact .text
    | date => exact .date
    | time => exact .time
  | measure m => exact measure_typed_moves h m
  | rangeScalar =>
    cases h with
    | range ha hb =>
      refine .range ?_ ?_
      · cases ha with
        | number => exact .number
        | ratio => exact .ratio
        | text => exact .text
        | date => exact .date
        | time => exact .time
      · cases hb with
        | number => exact .number
        | ratio => exact .ratio
        | text => exact .text
        | date => exact .date
        | time => exact .time
  | rangeMeasure m =>
    cases h with
    | range ha hb =>
      exact .range (R := .measure _) (measure_typed_moves ha m) (measure_typed_moves hb m)
  | inst s => cases h with | «instance» hi hd => exact .instance hi (s hd)
  | row e => cases h with | row hi ht => exact .row (e ▸ hi) ht
  | index s =>
    cases h with
    | index hl hs hd hi hm hk => exact .index hl hs hd hi (fun e he => s (hm e he)) hk
  | intermediate o =>
    cases h with
    | intermediate ds ha ht hd hs ho =>
      refine .intermediate ds ha (fun x hx => thunk_inst (ht x hx) (Finset.Subset.refl _)) hd
        (fun x hx π among h => ?_) fun G => ownedBy_moves (ho G) (o G)
      have moved := o x.1
      rw [h] at moved
      obtain ⟨π', ds', e', sub⟩ := originMoves_one moved
      exact (hs x hx π' ds' e').trans sub

theorem item_fits {Φ : Frame} {v : Value} {E E' : Base} (h : ItemT P S σ μ τ Φ v E)
    (hf : E.Fits E') : ItemT P S σ μ τ Φ v E' := by
  cases hf with
  | same => exact h
  | measure m => exact item_moves h (.measure (measureMoves_fits (measureMoves_refl Φ _) m))
  | range m => exact item_moves h (.rangeMeasure (measureMoves_fits (measureMoves_refl Φ _) m))
  | inst s => exact item_moves h (.inst s)
  | row m => cases h with | row _ ht => exact .instance ht m
  | index s hn =>
    cases h with
    | index hl hs hd hi hm hk => exact .index (hl.trans hn) hs hd hi (fun e he => s (hm e he)) hk

theorem thunk_item_moves {Φ' Φ : Frame} {ℓ : Thunk} {E E' : Base}
    (h : ThunkT P S σ μ τ' Φ' ℓ (.item E)) (hm : BaseMovesT P σ τ' τ Φ' Φ E E') :
    ThunkT P S σ μ τ Φ ℓ (.item E') := by
  cases h with
  | ready hn hv => cases hv with | item hv => exact .ready hn (.item (item_moves hv hm))
  | term hf ht hn hm' => exact .term hf ht hn (moves_trans hm' (.item hm))
  | veto hf => exact .veto hf

theorem thunk_item_fits {Φ : Frame} {ℓ : Thunk} {E E' : Base}
    (h : ThunkT P S σ μ τ Φ ℓ (.item E)) (hf : E.Fits E') (hg : Grounded P E') :
    ThunkT P S σ μ τ Φ ℓ (.item E') := by
  cases h with
  | ready hn hv => cases hv with | item hv => exact .ready hn (.item (item_fits hv hf))
  | veto hf => exact .veto hf
  | term hΦ ht hn hm =>
    cases hm with
    | item hm =>
      cases hf with
      | same => exact .term hΦ ht hn (.item hm)
      | measure m =>
        cases hm with
        | measure m' => exact .term hΦ ht hn (.item (.measure (measureMoves_fits m' m)))
      | range m =>
        cases hm with
        | rangeMeasure m' => exact .term hΦ ht hn (.item (.rangeMeasure (measureMoves_fits m' m)))
      | inst s =>
        cases hm with
        | inst s' => exact .term hΦ ht hn (.item (.inst (s'.trans s)))
      | row m =>
        cases hm with
        | row _ =>
          exact .term hΦ (weaken ht (.item (.row m)) hg) hn (.item (.inst (Finset.Subset.refl _)))
      | index s hn' =>
        cases hm with
        | index s' =>
          exact .term hΦ (weaken ht (.item (.index (s'.trans s) hn')) hg) hn
            (.item (.index (Finset.Subset.refl _)))

theorem value_moves {Φ' Φ : Frame} {v : Value} {T T' : Ty} (h : ValueT P S σ μ τ' Φ' v T)
    (hm : MovesT P σ τ' τ Φ' Φ T T') : ValueT P S σ μ τ Φ v T' := by
  cases hm with
  | item hm => cases h with | item h => exact .item (item_moves h hm)
  | list hm =>
    cases h with
    | list hl ht => exact .list hl fun ℓ hℓ => thunk_item_moves (ht ℓ hℓ) hm

theorem value_fits {Φ : Frame} {v : Value} {T T' : Ty} (h : ValueT P S σ μ τ Φ v T)
    (hf : T.Fits T') (hg : Grounded P T'.base) : ValueT P S σ μ τ Φ v T' := by
  cases hf with
  | item hf => cases h with | item h => exact .item (item_fits h hf)
  | list hf hn =>
    cases h with
    | list hl ht => exact .list (hl.trans hn) fun ℓ hℓ => thunk_item_fits (ht ℓ hℓ) hf hg

theorem thunk_moves {Φ' Φ : Frame} {ℓ : Thunk} {T T' : Ty} (h : ThunkT P S σ μ τ' Φ' ℓ T)
    (hm : MovesT P σ τ' τ Φ' Φ T T') : ThunkT P S σ μ τ Φ ℓ T' := by
  cases h with
  | ready hn hv => exact .ready hn (value_moves hv hm)
  | term hf ht hn hm' => exact .term hf ht hn (moves_trans hm' hm)
  | veto hf => exact .veto hf

/-! ## Instances -/

/-- How a well typed instance is made. -/
inductive InstView (P : Program) (S : Signature) (σ : Request) (μ : Mode) : Instance → Prop
  | root : InstView P S σ μ (.root P.root)
  | applied {τ Φ Γ f n arguments providers} : FrameT P S σ μ τ Φ Γ →
      HasType P S Γ (.apply f n arguments providers) (.item (.inst {f})) →
      Native P Γ.definition (.apply f n arguments providers) →
      InstView P S σ μ (.applied Φ f n arguments providers)
  | row {i D x p d} (j : Nat) : InstT P S σ μ i → P.definitionOf i = some D →
      D.parameters[x]? = some p → i.argument x = none → RowsOf (S.parameter i.definition x) d →
      InstView P S σ μ (.row i p.label j d)

theorem inst_view {i : Instance} (h : InstT P S σ μ i) : InstView P S σ μ i := by
  cases h with
  | spec e h =>
    subst e
    cases h with
    | root => exact .root
    | applied frame typed native => exact .applied (frame_strict frame) typed native
    | row j owner defined parameter open_ rows =>
      exact .row j (.spec rfl owner) defined parameter open_ rows
  | root => exact .root
  | applied _ frame typed native => exact .applied frame typed native
  | row j _ owner defined parameter open_ rows => exact .row j owner defined parameter open_ rows

theorem inst_strict {i : Instance} (h : InstT P S σ .strict i) : InstanceTyped P S σ i := by
  cases h with
  | spec _ h => exact h
  | root e => exact absurd rfl e
  | applied e => exact absurd rfl e
  | row _ e => exact absurd rfl e

theorem inst_root : InstT P S σ μ (.root P.root) := by
  by_cases h : μ = .strict
  · subst h
    exact .spec rfl .root
  · exact .root h

theorem inst_row {i : Instance} {D : Definition} {x : Nat} {p : Parameter} {d : Nat} (j : Nat)
    (hi : InstT P S σ μ i) (hD : P.definitionOf i = some D) (hp : D.parameters[x]? = some p)
    (ha : i.argument x = none) (hr : RowsOf (S.parameter i.definition x) d) :
    InstT P S σ μ (.row i p.label j d) := by
  by_cases h : μ = .strict
  · subst h
    exact .spec rfl (.row j (inst_strict hi) hD hp ha hr)
  · exact .row j h hi hD hp ha hr

/-- An application is typed only outside the bodies of list operators. -/
theorem apply_outside {Γ : Scope} {f n : Nat} {arguments : List (Nat × Bool × Term)}
    {providers : List (Nat × Term)} {T : Ty}
    (h : HasType P S Γ (.apply f n arguments providers) T) :
    Γ.body = false := by
  cases h with
  | fits hr _ _ _ =>
    cases hr with
    | apply _ _ _ hbody => exact hbody

theorem inst_applied {Φ : Frame} {Γ : Scope} {f n : Nat} {arguments : List (Nat × Bool × Term)}
    {providers : List (Nat × Term)} (hf : FrameT P S σ μ τ Φ Γ)
    (ht : HasType P S Γ (.apply f n arguments providers) (.item (.inst {f})))
    (hn : Native P Γ.definition (.apply f n arguments providers)) :
    InstT P S σ μ (.applied Φ f n arguments providers) := by
  by_cases h : μ = .strict
  · subst h
    have whole : FrameTyped P S σ Φ Γ := by
      cases hf with
      | root => exact .root
      | mk _ _ _ _ typed => exact typed rfl (apply_outside ht)
      | provider _ _ _ _ typed => exact typed rfl (apply_outside ht)
    exact .spec rfl (.applied whole ht hn)
  · exact .applied h hf ht hn

/-! ## Frames -/

theorem frame_inst {Φ : Frame} {Γ : Scope} {f : Nat} (h : FrameT P S σ μ τ Φ Γ)
    (hd : Γ.definition = some f) :
    ∃ i, Φ.inst = some i ∧ InstT P S σ μ i ∧ i.definition = f := by
  cases h with
  | root => cases hd
  | mk hi he _ _ _ _ => exact ⟨_, rfl, hi, Option.some.inj (he.symm.trans hd)⟩
  | provider hi he _ _ _ _ => exact ⟨_, rfl, hi, Option.some.inj (he.symm.trans hd)⟩

theorem frame_inst' {Φ : Frame} {Γ : Scope} {i : Instance} (h : FrameT P S σ μ τ Φ Γ)
    (hi : Φ.inst = some i) : InstT P S σ μ i ∧ Γ.definition = some i.definition := by
  cases h with
  | root => cases hi
  | mk ht he _ _ _ _ => cases hi; exact ⟨ht, he⟩
  | provider ht he _ _ _ _ => cases hi; exact ⟨ht, he⟩

/-- A frame is as well typed for its scope with another reader. -/
theorem frame_reader {Φ : Frame} {Γ : Scope} {R : Option Reader} (h : FrameT P S σ μ τ Φ Γ)
    (hd : Γ.definition ≠ none) : FrameT P S σ μ τ Φ { Γ with reader := R } := by
  have binders : BindersFormed P S Γ → BindersFormed P S { Γ with reader := R } :=
    fun h k T hk => formed_reader (h k T hk)
  have spec : ∀ {Φ : Frame}, Γ.definition ≠ none → FrameTyped P S σ Φ Γ →
      FrameTyped P S σ Φ { Γ with reader := R } := by
    intro Φ hd h
    cases h with
    | root => exact absurd rfl hd
    | mk instanced defined length typed formed =>
      exact .mk instanced defined length typed (binders formed)
    | provider instanced defined length typed formed =>
      exact .provider instanced defined length typed (binders formed)
  cases h with
  | root => exact absurd rfl hd
  | mk hi he hl hb typed formed =>
    exact .mk hi he hl hb (fun e b => spec hd (typed e b))
      fun e => ⟨(formed e).1, binders (formed e).2⟩
  | provider hi he hl hb typed formed =>
    exact .provider hi he hl hb (fun e b => spec hd (typed e b))
      fun e => ⟨(formed e).1, binders (formed e).2⟩

theorem frame_at {Φ : Frame} {Γ : Scope} (h : FrameT P S σ μ τ Φ Γ) (L : Level) :
    FrameT P S σ μ τ Φ (Γ.at L) := by
  by_cases hd : Γ.definition = none
  · cases h with
    | root => exact .root
    | mk _ he => cases he.symm.trans hd
    | provider _ he => cases he.symm.trans hd
  · exact frame_reader h hd

theorem frame_of {i : Instance} {Γ : Scope} (hi : InstT P S σ μ i)
    (hd : Γ.definition = some i.definition) (hb : Γ.binders = []) :
    FrameT P S σ μ ⊤ i.frame Γ := by
  refine .mk hi hd (by rw [hb]; rfl) (fun k ℓ T h => by simp at h) (fun e _ => ?_)
    fun _ => ⟨rfl, fun k T h => by simp [hb] at h⟩
  subst e
  have owner := inst_strict hi
  have length : ([] : List Thunk).length = Γ.binders.length := by rw [hb]; rfl
  have thunks : ∀ (k : Nat) ℓ T, ([] : List Thunk)[k]? = some ℓ → Γ.binders[k]? = some T →
      ThunkTyped P S σ (.mk i []) ℓ T := fun k ℓ T h => by simp at h
  have formed : ∀ (k : Nat) T, Γ.binders[k]? = some T → WellFormed P S Γ T :=
    fun k T h => by simp [hb] at h
  show FrameTyped P S σ (.mk i []) Γ
  constructor <;> assumption

theorem frame_provider {i : Instance} {Γ : Scope} (hi : InstT P S σ μ i)
    (hd : Γ.definition = some i.definition) (hb : Γ.binders = []) :
    FrameT P S σ μ ⊤ (.provider i []) Γ := by
  refine .provider hi hd (by rw [hb]; rfl) (fun k ℓ T h => by simp at h) (fun e _ => ?_)
    fun _ => ⟨rfl, fun k T h => by simp [hb] at h⟩
  subst e
  have owner := inst_strict hi
  have length : ([] : List Thunk).length = Γ.binders.length := by rw [hb]; rfl
  have thunks : ∀ (k : Nat) ℓ T, ([] : List Thunk)[k]? = some ℓ → Γ.binders[k]? = some T →
      ThunkTyped P S σ (.provider i []) ℓ T := fun k ℓ T h => by simp at h
  have formed : ∀ (k : Nat) T, Γ.binders[k]? = some T → WellFormed P S Γ T :=
    fun k T h => by simp [hb] at h
  constructor <;> assumption

theorem frame_bound {Φ : Frame} {Γ : Scope} (h : FrameT P S σ μ τ Φ Γ) :
    Φ.bound.length = Γ.binders.length := by
  cases h with
  | root => rfl
  | mk _ _ hl _ _ _ => exact hl
  | provider _ _ hl _ _ _ => exact hl

theorem frame_binder {Φ : Frame} {Γ : Scope} (h : FrameT P S σ μ τ Φ Γ) {k : Nat} {ℓ : Thunk}
    {T : Ty} (hk : Φ.bound[k]? = some ℓ) (hT : Γ.binders[k]? = some T) :
    ThunkT P S σ μ τ Φ ℓ T := by
  cases h with
  | root => cases hT
  | mk _ _ _ hb _ _ => exact hb k ℓ T hk hT
  | provider _ _ _ hb _ _ => exact hb k ℓ T hk hT

theorem extend_inst (Φ : Frame) (ℓ : Thunk) : (Φ.extend ℓ).inst = Φ.inst := by
  cases Φ <;> rfl

theorem extend_bound (Φ : Frame) (ℓ : Thunk) {k : Nat} (h : k < Φ.bound.length) :
    (Φ.extend ℓ).bound[k]? = Φ.bound[k]? := by
  cases Φ with
  | root => cases h
  | mk i ρ =>
    simp only [Frame.extend, Frame.bound] at h ⊢
    exact List.getElem?_append_left h
  | provider i ρ =>
    simp only [Frame.extend, Frame.bound] at h ⊢
    exact List.getElem?_append_left h

/-- A type says the same when the frame is extended. In `scoped` and `tidy` typing it is well formed
in the scope of the frame. -/
theorem moves_extend {Φ : Frame} {Γ : Scope} {T : Ty}
    (hl : Φ.bound.length = Γ.binders.length)
    (hw : μ ≠ .strict → τ = ⊤ ∧ BaseIn P S Γ T.base) (ℓ : Thunk) :
    MovesT P σ τ (deeper μ τ Γ.binders.length) Φ (Φ.extend ℓ) T T := by
  refine moves_of (baseMoves_of (fun _ _ => (extend_inst Φ ℓ).symm) fun π hπ trusted => ?_)
  have same : (∀ k, π.root = .binder k → k < Γ.binders.length) →
      ∀ o, Evaluates P σ Φ π.term o ↔ Evaluates P σ (Φ.extend ℓ) π.term o := fun h =>
    path_like (extend_inst Φ ℓ).symm fun k hk => (extend_bound Φ ℓ (hl ▸ h k hk)).symm
  have loose : μ ≠ .strict → Trusts τ π.root ∧ ∀ o,
      Evaluates P σ Φ π.term o ↔ Evaluates P σ (Φ.extend ℓ) π.term o := fun h => by
    obtain ⟨top, formed⟩ := hw h
    refine ⟨top ▸ trusts_top _, same fun k hk => ?_⟩
    have hr := mentions_root formed hπ
    rw [hk] at hr
    exact hr
  cases μ with
  | strict =>
    refine ⟨fun k hk => lt_of_lt_of_le (trusted k hk) (min_le_left _ _), same fun k hk => ?_⟩
    exact_mod_cast lt_of_lt_of_le (trusted k hk) (min_le_right _ _)
  | «scoped» => exact loose nofun
  | tidy => exact loose nofun

theorem frame_extend {Φ : Frame} {Γ : Scope} {ℓ : Thunk} {E : Base} (h : FrameT P S σ μ τ Φ Γ)
    (hd : Γ.definition ≠ none) (hw : BaseIn P S Γ E)
    (ht : ThunkT P S σ μ τ Φ ℓ (.item E)) :
    FrameT P S σ μ (deeper μ τ Γ.binders.length) (Φ.extend ℓ) (Γ.bind E) := by
  have length := frame_bound h
  have side : (μ ≠ .strict → τ = ⊤ ∧ BindersFormed P S Γ) → μ ≠ .strict →
      deeper μ τ Γ.binders.length = ⊤ ∧ BindersFormed P S (Γ.bind E) := fun formed e =>
    ⟨by
      cases μ with
      | strict => exact absurd rfl e
      | «scoped» => rfl
      | tidy => rfl, formed_bind (formed e).2 hw⟩
  have bound : ∀ ρ : List Thunk, Φ.bound = ρ → ρ.length = Γ.binders.length →
      (∀ (k : Nat) ℓ T, ρ[k]? = some ℓ → Γ.binders[k]? = some T → ThunkT P S σ μ τ Φ ℓ T) →
      (μ ≠ .strict → τ = ⊤ ∧ BindersFormed P S Γ) →
      ∀ (k : Nat) ℓ' T, (ρ ++ [ℓ])[k]? = some ℓ' → (Γ.bind E).binders[k]? = some T →
        ThunkT P S σ μ (deeper μ τ Γ.binders.length) (Φ.extend ℓ) ℓ' T := by
    intro ρ _ hl hρ formed k ℓ' T hk hT
    simp only [Scope.bind] at hT
    rcases Nat.lt_or_ge k ρ.length with hlt | hge
    · rw [List.getElem?_append_left hlt] at hk
      rw [List.getElem?_append_left (hl ▸ hlt)] at hT
      exact thunk_moves (hρ k ℓ' T hk hT) (moves_extend length
        (fun e => ⟨(formed e).1, base_in ((formed e).2 k T hT)⟩) ℓ)
    · rw [List.getElem?_append_right hge] at hk
      rw [List.getElem?_append_right (hl ▸ hge), ← hl] at hT
      obtain ⟨hn, rfl⟩ := List.getElem?_eq_some_iff.mp hk
      obtain ⟨hn', rfl⟩ := List.getElem?_eq_some_iff.mp hT
      simpa using thunk_moves ht (moves_extend (T := .item E) length
        (fun e => ⟨(formed e).1, hw⟩) ℓ)
  cases h with
  | root => exact absurd rfl hd
  | mk hi he hl hρ _ formed =>
    refine .mk hi he ?_ (bound _ rfl hl hρ formed) (fun _ b => by cases b) (side formed)
    simp [Scope.bind, hl]
  | provider hi he hl hρ _ formed =>
    refine .provider hi he ?_ (bound _ rfl hl hρ formed) (fun _ b => by cases b) (side formed)
    simp [Scope.bind, hl]

/-! ## Owners among owners -/

theorem ownerOf_mem {α : Type} {W : List (Nat × α)} {G : Nat} {a : α} (h : ownerOf W G = some a) :
    (G, a) ∈ W := by
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
  have e : x.1 = G := of_decide_eq_true
    (List.find?_some (p := fun y : Nat × α => decide (y.1 = G)) hx)
  exact e ▸ List.mem_of_find?_eq_some hx

theorem ownerOf_none {α : Type} {W : List (Nat × α)} {G : Nat} (h : G ∉ W.map (·.1)) :
    ownerOf W G = none := by
  cases e : ownerOf W G with
  | none => rfl
  | some a => exact absurd (List.mem_map.mpr ⟨_, ownerOf_mem e, rfl⟩) h

/-- Among pairs with ascending families there is one for a family. -/
theorem pair_unique {α : Type} {W : List (Nat × α)} (h : (W.map (·.1)).Pairwise (· < ·)) {G : Nat}
    {a b : α} (ha : (G, a) ∈ W) (hb : (G, b) ∈ W) : a = b := by
  have apart : (W.map (·.1)).Nodup := h.imp fun h => Nat.ne_of_lt h
  exact (Prod.mk.inj (List.inj_on_of_nodup_map apart ha hb rfl)).2

theorem ownerOf_some {α : Type} {W : List (Nat × α)} (h : (W.map (·.1)).Pairwise (· < ·)) {G : Nat}
    {a : α} (ha : (G, a) ∈ W) : ownerOf W G = some a := by
  cases e : ownerOf W G with
  | some b => rw [pair_unique h ha (ownerOf_mem e)]
  | none =>
    unfold ownerOf at e
    rw [Option.map_eq_none_iff, List.find?_eq_none] at e
    exact absurd (decide_eq_true rfl) (e _ ha)

theorem ownerOf_map {α β : Type} (f : α → β) (G : Nat) : ∀ W : List (Nat × α),
    ownerOf (W.map fun x => (x.1, f x.2)) G = (ownerOf W G).map f := by
  intro W
  unfold ownerOf
  rw [List.find?_map, Option.map_map, Option.map_map]
  rfl

/-- A term that is an owner spells a path, of instances of some definitions. -/
theorem origin_some {Γ : Scope} {ω : Term} {o : Origin} (h : OriginOf P S Γ (some ω) o) :
    ∃ π ds, o = .one π ds ∧ ω.path = some π ∧ HasType P S Γ ω (.item (.inst ds)) := by
  cases h with
  | path hπ ht => exact ⟨_, _, rfl, hπ, ht⟩

/-! ## Native terms -/

theorem native_part {d : Option Nat} {t s : Term} (h : Native P d t) (hs : s ∈ t.parts) :
    Native P d s := fun f n as bs ho => h f n as bs (.part hs ho)

theorem occurs_path : ∀ {t : Term} {π : Path}, t.path = some π → ∀ {s : Term}, Occurs t s →
    ∃ π', s.path = some π'
  | .project e label, π, h, s, ho => by
    cases ho with
    | self => exact ⟨_, h⟩
    | part hs ho =>
      simp only [Term.path, Option.map_eq_some_iff] at h
      obtain ⟨ρ, hρ, -⟩ := h
      rw [List.mem_singleton.mp hs] at ho
      exact occurs_path hρ ho
  | .self, π, h, s, ho | .parameter _, π, h, s, ho | .result _, π, h, s, ho
  | .binder _, π, h, s, ho => by
    cases ho with
    | self => exact ⟨_, h⟩
    | part hs _ => cases hs
  | .boolean _, _, h, _, _ | .number _, _, h, _, _ | .ratio _, _, h, _, _ | .text _, _, h, _, _
  | .date _ _, _, h, _, _ | .time _ _, _, h, _, _ | .instant, _, h, _, _
  | .primitive _ _, _, h, _, _ | .junction _ _, _, h, _, _ | .choose _ _, _, h, _, _
  | .veto _, _, h, _, _ | .isVeto _, _, h, _, _ | .apply _ _ _ _, _, h, _, _
  | .implicit _, _, h, _, _ | .list _, _, h, _, _ | .each _ _ _, _, h, _, _ | .end _ _, _, h, _, _
  | .quantity _ _ _ _, _, h, _, _ | .magnitude _ _ _, _, h, _, _ | .measured _ _ _ _, _, h, _, _
  | .total _ _ _ _, _, h, _, _ => by cases h

/-- A path has no applications. -/
theorem native_path {d : Option Nat} {t : Term} {π : Path} (h : t.path = some π) :
    Native P d t := by
  intro f n as bs ho
  obtain ⟨π', e⟩ := occurs_path h ho
  cases e

theorem native_veto {d : Option Nat} {message : Nat} :
    Native P d (.veto message) := by
  intro f n as bs ho
  cases ho with | part hs _ => cases hs

theorem native_term {d : Option Nat} {t : Term} (h : t ∈ P.terms d) : Native P d t :=
  fun _ _ _ _ ho => ⟨t, h, ho⟩

theorem native_quantity {Γ : Scope} {d : Option Nat} {n : ℚ} {F u : Nat} {ω : List (Nat × Term)}
    {T : Ty} (h : HasType P S Γ (.quantity n F u ω) T) : Native P d (.quantity n F u ω) := by
  intro f n as bs ho
  cases h with
  | fits hr _ _ _ =>
    cases hr with
    | quantity _ _ ascending _ origins _ =>
      cases ho with
      | part hs ho =>
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hs
        have owner := origins x.1
        rw [ownerOf_some ascending (a := x.2) hx] at owner
        obtain ⟨_, _, -, hπ, -⟩ := origin_some owner
        exact native_path hπ _ _ _ _ ho

/-- A literal argument has no applications. -/
theorem native_literal {Γ : Scope} {d : Option Nat} {t : Term} {T : Ty} (hl : IsLiteralArgument t)
    (h : HasType P S Γ t T) : Native P d t := by
  rcases hl with ⟨n, F, u, ω, rfl⟩ | ⟨a, b, rfl, ⟨n, F, u, ω, rfl⟩, ⟨n', F', u', ω', rfl⟩⟩
  · exact native_quantity h
  · intro f m as bs ho
    cases h with
    | fits hr _ _ _ =>
      have : ∃ R, HasType P S Γ (.quantity n F u ω) (.item (EndType.base R)) ∧
          HasType P S Γ (.quantity n' F' u' ω') (.item (EndType.base R)) := by
        cases hr with
        | range ha hb => exact ⟨_, ha, hb⟩
        | plain _ _ ht => cases ht <;> simp_all
        | measuredPlain _ row => cases row <;> simp_all [Comparison]
      obtain ⟨R, ha, hb⟩ := this
      cases ho with
      | part hs ho =>
        simp only [Term.parts, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl
        · exact native_quantity ha _ _ _ _ ho
        · exact native_quantity hb _ _ _ _ ho

/-! ## The terms of a program -/

theorem terms_default {f x : Nat} {D : Definition} {p : Parameter} {t : Term}
    (hD : P.definitions[f]? = some D) (hp : D.parameters[x]? = some p) (ht : p.default = some t) :
    t ∈ P.terms (some f) := by
  refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨D, by simp [hD], ?_⟩)
  refine List.mem_append_left _ (List.mem_append_left _ ?_)
  exact List.mem_flatMap.mpr ⟨p, List.mem_of_getElem? hp, by simp [ht]⟩

theorem terms_condition {f x : Nat} {D : Definition} {p : Parameter} {c : Predicate}
    (hD : P.definitions[f]? = some D) (hp : D.parameters[x]? = some p) (hc : c ∈ p.predicates) :
    c.condition ∈ P.terms (some f) := by
  refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨D, by simp [hD], ?_⟩)
  refine List.mem_append_left _ (List.mem_append_left _ ?_)
  exact List.mem_flatMap.mpr ⟨p, List.mem_of_getElem? hp,
    List.mem_append_right _ (List.mem_map.mpr ⟨c, hc, rfl⟩)⟩

theorem terms_body {f : Nat} {D : Definition} {q : Result} (hD : P.definitions[f]? = some D)
    (hq : q ∈ D.results) : q.body ∈ P.terms (some f) := by
  refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨D, by simp [hD], ?_⟩)
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨q, hq, rfl⟩))

theorem terms_provider {f : Nat} {D : Definition} {b : Nat × Term} (hD : P.definitions[f]? = some D)
    (hb : b ∈ D.providers) : b.2 ∈ P.terms (some f) := by
  refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨D, by simp [hD], ?_⟩)
  exact List.mem_append_right _ (List.mem_map.mpr ⟨b, hb, rfl⟩)

theorem terms_scale {F u : Nat} {ds : List (Nat × Term)} {d : Nat × Term}
    (hu : P.unit F u = some (.dynamic ds)) (hd : d ∈ ds) : d.2 ∈ P.terms (some d.1) := by
  simp only [Program.unit, Option.bind_eq_bind, Option.bind_eq_some_iff] at hu
  obtain ⟨scales, hF, hu⟩ := hu
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨scales, List.mem_of_getElem? hF, ?_⟩)
  refine List.mem_flatMap.mpr ⟨_, List.mem_of_getElem? hu, ?_⟩
  exact List.mem_map.mpr ⟨d, by simp [hd], rfl⟩

/-! ## Instances and bindings -/

/-- The inversion of a typed application. -/
structure Application (P : Program) (S : Signature) (Γ : Scope) (f : Nat)
    (arguments : List (Nat × Bool × Term)) (providers : List (Nat × Term)) : Prop where
  definition : ∃ D, P.definitions[f]? = some D
  within : ∀ x literal t, (x, literal, t) ∈ arguments →
    ∃ D, P.definitions[f]? = some D ∧ x < D.parameters.length
  free : ∀ x literal t, (x, literal, t) ∈ arguments → Rowless (S.parameter f x)
  pathless : ∀ x t, (x, false, t) ∈ arguments → ¬ IsVeto t → Pathless (S.parameter f x)
  argument : ∀ x t, (x, false, t) ∈ arguments → ¬ IsVeto t →
    ∃ L, HasType P S (Γ.at L) t (S.parameter f x)
  literal : ∀ x t, (x, true, t) ∈ arguments → IsLiteralArgument t ∧
    ∃ L, HasType P S (Γ.literal f L) t (S.parameter f x)
  provider : ∀ g t, (g, t) ∈ providers → ¬ S.fixed g ∧ ∃ L, HasType P S (Γ.at L) t (S.implicit g)
  body : Γ.body = false

theorem application {Γ : Scope} {f n : Nat} {arguments : List (Nat × Bool × Term)}
    {providers : List (Nat × Term)} {T : Ty}
    (h : HasType P S Γ (.apply f n arguments providers) T) :
    Application P S Γ f arguments providers := by
  have outside := apply_outside h
  cases h with
  | fits hr _ _ _ =>
    cases hr with
    | apply as bs hD _ _ _ _ hx hp ha hl hl' _ hg hb _ =>
      exact ⟨⟨_, hD⟩, fun x l t m => ⟨_, hD, (hx x l t m).1⟩, fun x l t m => (hx x l t m).2, hp,
        fun x t m hv => ⟨_, ha x t m hv⟩,
        fun x t m => ⟨hl x t m, _, hl' x t m⟩, fun g t m => ⟨(hg g t m).2, _, hb g t m⟩, outside⟩

theorem rows_cases {T : Ty} {d : Nat} (h : RowsOf T d) :
    (∃ n, T = .list (.inst {d}) n) ∨ ∃ n, T = .list (.row d) n := by
  cases h with
  | inst => exact .inl ⟨_, rfl⟩
  | row => exact .inr ⟨_, rfl⟩

theorem definition_of (hP : ProgramTyped P S) {i : Instance} (hi : InstT P S σ μ i) :
    ∃ D, P.definitionOf i = some D := by
  cases inst_view hi with
  | root => exact ⟨_, List.getElem?_eq_getElem hP.root⟩
  | applied _ ht _ => exact (application ht).definition
  | @row i D x p d j hi hD hp ha hr =>
    have hw := ((hP.definitions _ D hD).parameters x p hp).wellFormed
    rcases rows_cases hr with ⟨n, e⟩ | ⟨n, e⟩
    · rw [e] at hw
      exact ⟨_, List.getElem?_eq_getElem (hw.1.2 d (by simp))⟩
    · rw [e] at hw
      have hd : i.definition = d := Option.some.inj hw.1
      subst hd
      exact ⟨D, hD⟩

theorem provider_typed (hP : ProgramTyped P S) {i : Instance} {g : Nat} {t : Term}
    (hi : InstT P S σ μ i) (h : P.provider i g = some t) :
    ¬ S.fixed g ∧ TermT P S σ μ ⊤ (.provider i []) (.of i.definition) t (S.implicit g) := by
  simp only [Program.provider, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨D, hD, b, hb, h⟩ := h
  cases h
  have hm := List.mem_of_find?_eq_some hb
  have hg : b.1 = g := by simpa using List.find?_some hb
  subst hg
  obtain ⟨-, hf, L, -, ht⟩ := (hP.definitions _ D hD).providers b hm
  exact ⟨hf, frame_provider hi rfl rfl, ht, native_term (terms_provider hD hm)⟩

/-- A binding that an instance has is of a typed term, in a frame that is not of a body. -/
def Bound (P : Program) (S : Signature) (σ : Request) (μ : Mode) (g : Nat)
    (b : Option (Frame × Term)) : Prop :=
  (S.fixed g → b = none) ∧
    ∀ Φ t, b = some (Φ, t) → ∃ τ Γ, Γ.body = false ∧ TermT P S σ μ τ Φ Γ t (S.implicit g)

theorem bound_none {g : Nat} : Bound P S σ μ g none := ⟨fun _ => rfl, fun _ _ h => by cases h⟩

theorem bound_provider (hP : ProgramTyped P S) {i : Instance} {g : Nat} {t : Term}
    (hi : InstT P S σ μ i) (h : P.provider i g = some t) :
    Bound P S σ μ g (some (.provider i [], t)) := by
  obtain ⟨hf, ht⟩ := provider_typed hP hi h
  exact ⟨fun hg => absurd hg hf, fun Φ t' e => by cases e; exact ⟨⊤, _, rfl, ht⟩⟩

/-- A binding that an application has is of a typed term. -/
theorem bound_application {Φ : Frame} {Γ : Scope} {f n : Nat}
    {arguments : List (Nat × Bool × Term)} {providers : List (Nat × Term)} {b : Nat × Term}
    (hΦ : FrameT P S σ μ τ Φ Γ)
    (ht : HasType P S Γ (.apply f n arguments providers) (.item (.inst {f})))
    (hn : Native P Γ.definition (.apply f n arguments providers)) (hm : b ∈ providers) :
    Bound P S σ μ b.1 (some (Φ, b.2)) := by
  obtain ⟨hf, L, ht'⟩ := (application ht).provider _ _ hm
  refine ⟨fun h => absurd h hf, fun Φ t e => ?_⟩
  cases e
  exact ⟨τ, Γ.at L, (application ht).body, frame_at hΦ L, ht', native_part hn
    (List.mem_append_right _ (List.mem_map.mpr ⟨b, hm, rfl⟩))⟩

theorem received_typed (hP : ProgramTyped P S) (g : Nat) : ∀ i : Instance, InstT P S σ μ i →
    Bound P S σ μ g (i.received P g)
  | .root _, _ => by unfold Instance.received; exact bound_none
  | .row i l j d, h => by
    have hi : InstT P S σ μ i := by cases inst_view h; assumption
    unfold Instance.received
    split
    · rename_i e he
      exact bound_provider hP hi he
    · exact received_typed hP g i hi
  | .applied .root f n arguments providers, h => by
    unfold Instance.received
    cases inst_view h with
    | applied hΦ ht hn =>
      split
      · rename_i b hb
        have hm := List.mem_of_find?_eq_some hb
        have hg : b.1 = g := by simpa using List.find?_some hb
        subst hg
        exact bound_application hΦ ht hn hm
      · exact bound_none
  | .applied (.mk i ρ) f n arguments providers, h => by
    unfold Instance.received
    cases inst_view h with
    | applied hΦ ht hn =>
      split
      · rename_i b hb
        have hm := List.mem_of_find?_eq_some hb
        have hg : b.1 = g := by simpa using List.find?_some hb
        subst hg
        exact bound_application hΦ ht hn hm
      · have hi := (frame_inst' hΦ rfl).1
        simp only
        split
        · rename_i e he
          exact bound_provider hP hi he
        · exact received_typed hP g i hi
  | .applied (.provider i ρ) f n arguments providers, h => by
    unfold Instance.received
    cases inst_view h with
    | applied hΦ ht hn =>
      split
      · rename_i b hb
        have hm := List.mem_of_find?_eq_some hb
        have hg : b.1 = g := by simpa using List.find?_some hb
        subst hg
        exact bound_application hΦ ht hn hm
      · exact received_typed hP g i (frame_inst' hΦ rfl).1

theorem bindings (hP : ProgramTyped P S) {Φ : Frame} {Γ : Scope} (h : FrameT P S σ μ τ Φ Γ)
    (g : Nat) : Bound P S σ μ g (Φ.binding P g) := by
  cases Φ with
  | root => unfold Frame.binding; exact bound_none
  | mk i ρ =>
    have hi := (frame_inst' h rfl).1
    cases he : P.provider i g with
    | some e =>
      simp only [Frame.binding, he]
      exact bound_provider hP hi he
    | none =>
      simp only [Frame.binding, he]
      exact received_typed hP g i hi
  | provider i ρ =>
    unfold Frame.binding
    exact received_typed hP g i (frame_inst' h rfl).1

/-- The site of an instance, for a request. -/
theorem instance_site : ∀ i : Instance, InstT P S σ μ i →
    ∃ bound, InstanceSite P S i.path i.definition bound ∧
      ∀ x, i.argument x = none → x ∉ bound := by
  have none_bound : ∀ {Φ : Frame} {f n x : Nat} {arguments : List (Nat × Bool × Term)}
      {providers : List (Nat × Term)},
      (Instance.applied Φ f n arguments providers).argument x = none →
        x ∉ arguments.map (·.1) := by
    intro Φ f n x arguments providers h hm
    simp only [Instance.argument, Option.map_eq_none_iff, List.find?_eq_none,
      decide_eq_true_eq] at h
    obtain ⟨a, ha, e⟩ := List.mem_map.mp hm
    exact h a ha e
  intro i
  suffices H : ∀ n (i : Instance), sizeOf i ≤ n → InstT P S σ μ i →
      ∃ bound, InstanceSite P S i.path i.definition bound ∧
        ∀ x, i.argument x = none → x ∉ bound from H _ i le_rfl
  intro n
  induction n with
  | zero => intro i hn; cases i <;> simp at hn
  | succ n ih =>
    intro i hn h
    cases inst_view h with
    | root => exact ⟨[], by simpa [Instance.path, Instance.definition] using .root, by simp⟩
    | @applied _ Φ Γ f m arguments providers hΦ ht hN =>
      refine ⟨arguments.map (·.1), ?_, fun x hx => none_bound hx⟩
      have ha := hN _ _ _ _ .self
      cases Φ with
      | root =>
        cases hΦ
        exact .binding ha
      | mk j ρ =>
        obtain ⟨hj, hd⟩ := frame_inst' hΦ rfl
        rw [hd] at ha
        obtain ⟨b, hs, -⟩ := ih j (by simp at hn; omega) hj
        simp only [Instance.path, Instance.definition]
        exact .application hs ha
      | provider j ρ =>
        obtain ⟨hj, hd⟩ := frame_inst' hΦ rfl
        rw [hd] at ha
        obtain ⟨b, hs, -⟩ := ih j (by simp at hn; omega) hj
        simp only [Instance.path, Instance.definition]
        exact .application hs ha
    | row j hj hD hp ha hr =>
      obtain ⟨b, hs, hb⟩ := ih _ (by simp at hn; omega) hj
      refine ⟨[], ?_, by simp⟩
      simp only [Instance.path, Instance.definition]
      exact .row j hs hD hp (hb _ ha) hr

theorem constrained {i : Instance} {D : Definition} {x : Nat} {p : Parameter}
    (hi : InstT P S σ μ i) (hD : P.definitionOf i = some D) (hp : D.parameters[x]? = some p)
    (ha : i.argument x = none) :
    Constrains P S (i.path ++ [.label p.label]) (S.parameter i.definition x) := by
  obtain ⟨b, hs, hb⟩ := instance_site i hi
  exact .mk hs hD hp (hb x ha)

/-! ## Fields -/

theorem find_label {α : Type} {f : α → Nat} {l : List α} (hn : (l.map f).Nodup) {x : Nat} {p : α}
    (hp : l[x]? = some p) : l.findIdx? (fun q => decide (f q = f p)) = some x := by
  obtain ⟨hx, e⟩ := List.getElem?_eq_some_iff.mp hp
  rw [List.findIdx?_eq_some_iff_getElem]
  refine ⟨hx, by simp [e], fun j hj => ?_⟩
  simp only [decide_eq_true_eq]
  intro h
  have : (l.map f)[j]'(by simp; omega) = (l.map f)[x]'(by simpa using hx) := by
    simp [h, e]
  have := (List.Nodup.getElem_inj_iff hn).mp this
  omega

theorem field_parameter {D : Definition}
    (hn : (D.parameters.map (·.label) ++ D.results.map (·.label)).Nodup) {x : Nat} {p : Parameter}
    (hp : D.parameters[x]? = some p) : D.field p.label = some (.parameter x) := by
  unfold Definition.field
  rw [find_label (f := Parameter.label) (List.nodup_append.mp hn).1 hp]

theorem field_result {D : Definition}
    (hn : (D.parameters.map (·.label) ++ D.results.map (·.label)).Nodup) {r : Nat} {q : Result}
    (hq : D.results[r]? = some q) : D.field q.label = some (.result r) := by
  obtain ⟨-, hr, hd⟩ := List.nodup_append.mp hn
  have : D.parameters.findIdx? (fun p => decide (p.label = q.label)) = none := by
    rw [List.findIdx?_eq_none_iff]
    intro p hp
    simp only [decide_eq_false_iff_not]
    exact hd _ (List.mem_map.mpr ⟨p, hp, rfl⟩) _
      (List.mem_map.mpr ⟨q, List.mem_of_getElem? hq, rfl⟩)
  unfold Definition.field
  rw [this]
  simp only
  rw [find_label (f := Result.label) hr hq]
  rfl

theorem field_cases {D : Definition} {label : Nat} {t : Term} (h : D.field label = some t) :
    (∃ x p, t = .parameter x ∧ D.parameters[x]? = some p) ∨
      ∃ r q, t = .result r ∧ D.results[r]? = some q := by
  unfold Definition.field at h
  split at h
  · rename_i x hx
    cases h
    have := (List.findIdx?_eq_some_iff_getElem.mp hx).1
    exact .inl ⟨x, _, rfl, List.getElem?_eq_getElem this⟩
  · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    have := (List.findIdx?_eq_some_iff_getElem.mp hr).1
    exact .inr ⟨r, _, rfl, List.getElem?_eq_getElem this⟩

/-- A parameter in the scope of its definition. -/
theorem parameter_typed (hP : ProgramTyped P S) {i : Instance} {D : Definition} {x : Nat}
    (hi : InstT P S σ μ i) (hD : P.definitionOf i = some D) (hx : x < D.parameters.length) :
    TermT P S σ μ ⊤ i.frame (.of i.definition) (.parameter x) (S.parameter i.definition x) := by
  have hw := ((hP.definitions _ D hD).parameters x _ (List.getElem?_eq_getElem hx)).wellFormed
  refine ⟨frame_of hi rfl rfl, .fits (.parameter rfl hD hx ?_) hw (fits_refl _) hw,
    native_path (π := ⟨.parameter x, []⟩) rfl⟩
  intro r hr
  cases hr

theorem result_typed (hP : ProgramTyped P S) {i : Instance} {D : Definition} {r : Nat}
    (hi : InstT P S σ μ i) (hD : P.definitionOf i = some D) (hr : r < D.results.length) :
    TermT P S σ μ ⊤ i.frame (.of i.definition) (.result r) (S.result i.definition r) := by
  have hw := ((hP.definitions _ D hD).results r _ (List.getElem?_eq_getElem hr)).1
  refine ⟨frame_of hi rfl rfl, .fits (.result rfl hD hr ?_) hw (fits_refl _) hw,
    native_path (π := ⟨.result r, []⟩) rfl⟩
  intro r hr
  cases hr

/-- The body of a result in the scope of its definition. -/
theorem body_typed (hP : ProgramTyped P S) {i : Instance} {D : Definition} {r : Nat} {q : Result}
    (hi : InstT P S σ μ i) (hD : P.definitionOf i = some D) (hq : D.results[r]? = some q) :
    WellFormed P S (.of i.definition) (S.result i.definition r) ∧
      TermT P S σ μ ⊤ i.frame (.of i.definition) q.body (S.result i.definition r) := by
  obtain ⟨hw, -, ht⟩ := (hP.definitions _ D hD).results r q hq
  exact ⟨hw, frame_of hi rfl rfl, ht, native_term (terms_body hD (List.mem_of_getElem? hq))⟩

theorem field_typed (hP : ProgramTyped P S) {i : Instance} {D : Definition} {label : Nat} {t : Term}
    {T : Ty} (hi : InstT P S σ μ i) (hD : P.definitionOf i = some D)
    (ht : D.field label = some t) (hT : FieldType P S i.definition label T) :
    TermT P S σ μ ⊤ i.frame (.of i.definition) t T := by
  cases hT with
  | parameter hD' ht' =>
    cases hD.symm.trans hD'
    cases ht.symm.trans ht'
    rcases field_cases ht with ⟨x, p, e, hp⟩ | ⟨r, q, e, -⟩
    · cases e
      exact parameter_typed hP hi hD (List.getElem?_eq_some_iff.mp hp).1
    · cases e
  | result hD' ht' =>
    cases hD.symm.trans hD'
    cases ht.symm.trans ht'
    rcases field_cases ht with ⟨x, p, e, -⟩ | ⟨r, q, e, hq⟩
    · cases e
    · cases e
      exact result_typed hP hi hD (List.getElem?_eq_some_iff.mp hq).1

theorem field_exists (hP : ProgramTyped P S) {d label : Nat} {e : Term} {T : Ty}
    (h : FieldFits P S d label e T) : ∃ D T' t, P.definitions[d]? = some D ∧
      FieldType P S d label T' ∧ D.field label = some t ∧ (T'.lift D e.path).Fits T ∧
      WellFormed P S (.of d) T' := by
  obtain ⟨D, T', hD, hT, hf⟩ := h
  cases hT with
  | parameter hD' ht =>
    cases hD.symm.trans hD'
    rcases field_cases ht with ⟨x, p, e, hp⟩ | ⟨r, q, e, -⟩
    · cases e
      exact ⟨D, _, _, hD, .parameter hD ht, ht, hf,
        ((hP.definitions _ D hD).parameters _ _ hp).wellFormed⟩
    · cases e
  | result hD' ht =>
    cases hD.symm.trans hD'
    rcases field_cases ht with ⟨x, p, e, -⟩ | ⟨r, q, e, hq⟩
    · cases e
    · cases e
      exact ⟨D, _, _, hD, .result hD ht, ht, hf, ((hP.definitions _ D hD).results _ _ hq).1⟩

/-! ## Lifting -/

/-- A term with a value has no other outcome. -/
theorem outcomes_of {Φ : Frame} {t : Term} {o₀ : Outcome} (h : Evaluates P σ Φ t o₀) (o : Outcome) :
    Evaluates P σ Φ t o ↔ o = o₀ :=
  ⟨fun h' => h'.unique h, fun e => e ▸ h⟩

/-- A field of a term whose value is an instance has the outcomes that the field has there. -/
theorem project_known {Φ : Frame} {s t : Term} {i : Instance} {D : Definition} {label : Nat}
    (hs : Evaluates P σ Φ s (.value (.instance i))) (hD : P.definitionOf i = some D)
    (ht : D.field label = some t) (o : Outcome) :
    Evaluates P σ i.frame t o ↔ Evaluates P σ Φ (.project s label) o := by
  refine ⟨fun h => .project hs hD ht h, fun h => ?_⟩
  cases h with
  | project he hD' ht' ho =>
    cases he.unique hs
    cases hD'.symm.trans hD
    cases ht'.symm.trans ht
    exact ho
  | noInstance he hn => exact absurd (he.unique hs) (hn _)

theorem origin_lift (hP : ProgramTyped P S) {Φ : Frame} {i : Instance} {D : Definition}
    {e : Option Path} (hD : P.definitionOf i = some D)
    (he : ∀ ρ, e = some ρ → Evaluates P σ Φ ρ.term (.value (.instance i))) (o : Origin) :
    OriginMovesT P σ ⊤ τ i.frame Φ o (o.lift D e) := by
  cases o with
  | none => exact .none
  | several => exact .several
  | one π ds =>
    unfold Origin.lift
    simp only
    split
    · rename_i ρ labels hl
      have hρ := he ρ rfl
      refine .one (Finset.Subset.refl _) fun _ => ⟨trusts_top _, fun o => ?_⟩
      unfold Path.term
      simp only [List.foldl_append]
      refine same_labels (fun o => ?_) o
      have hn := (hP.definitions _ D hD).labels
      change Evaluates P σ i.frame π.root.term o ↔
        Evaluates P σ Φ (labels.foldl .project ρ.term) o
      cases hr : π.root with
      | self =>
        rw [hr] at hl
        cases hl
        have self : Evaluates P σ i.frame .self (.value (.instance i)) := .self rfl
        exact (outcomes_of self o).trans (outcomes_of hρ o).symm
      | parameter x =>
        rw [hr] at hl
        simp only [Definition.labelsTo, Option.map_eq_some_iff] at hl
        obtain ⟨p, hp, rfl⟩ := hl
        exact project_known hρ hD (field_parameter hn hp) o
      | result r =>
        rw [hr] at hl
        simp only [Definition.labelsTo, Option.map_eq_some_iff] at hl
        obtain ⟨q, hq, rfl⟩ := hl
        exact project_known hρ hD (field_result hn hq) o
      | binder k => rw [hr] at hl; cases hl
    · exact .several

theorem base_lift (hP : ProgramTyped P S) {Φ : Frame} {i : Instance} {D : Definition}
    {e : Option Path} (hD : P.definitionOf i = some D)
    (he : ∀ ρ, e = some ρ → Evaluates P σ Φ ρ.term (.value (.instance i))) {E : Base}
    (hE : ∀ d, E ≠ .row d) : BaseMovesT P σ ⊤ τ i.frame Φ E (E.lift D e) := by
  cases E with
  | boolean => exact .boolean
  | scalar => exact .scalar
  | measure m =>
    exact .measure ⟨rfl, Finset.Subset.refl _, fun _ => origin_lift hP hD he _⟩
  | range R =>
    cases R with
    | scalar => exact .rangeScalar
    | measure m =>
      exact .rangeMeasure ⟨rfl, Finset.Subset.refl _, fun _ => origin_lift hP hD he _⟩
  | inst => exact .inst (Finset.Subset.refl _)
  | row d => exact absurd rfl (hE d)
  | index => exact .index (Finset.Subset.refl _)
  | intermediate => exact .intermediate fun _ => origin_lift hP hD he _

theorem lift_grounded {f : Nat} {D : Definition} {e : Option Path} {E : Base}
    (hD : P.definitions[f]? = some D) (hw : BaseIn P S (.of f) E) : Grounded P (E.lift D e) := by
  cases E with
  | row d =>
    have hd : f = d := Option.some.inj hw
    subst hd
    refine ⟨by simp, fun d hd => ?_⟩
    rw [Finset.mem_singleton.mp hd]
    exact (List.getElem?_eq_some_iff.mp hD).1
  | inst => exact hw
  | index => exact hw
  | boolean => trivial
  | scalar => trivial
  | measure => trivial
  | range R => cases R <;> trivial
  | intermediate => trivial

theorem value_lift (hP : ProgramTyped P S) {Φ : Frame} {i : Instance} {D : Definition}
    {e : Option Path} (hD : P.definitionOf i = some D)
    (he : ∀ ρ, e = some ρ → Evaluates P σ Φ ρ.term (.value (.instance i))) {v : Value} {T : Ty}
    (hw : WellFormed P S (.of i.definition) T) (h : ValueT P S σ μ ⊤ i.frame v T) :
    ValueT P S σ μ τ Φ v (T.lift D e) := by
  have hg := lift_grounded (e := e) hD (base_in hw)
  by_cases hE : ∃ d, T.base = .row d
  · obtain ⟨d, hE⟩ := hE
    cases T with
    | item E =>
      simp only [Ty.base] at hE hg
      subst hE
      exact value_moves (value_fits h (.item (.row (Finset.mem_singleton_self d))) hg)
        (.item (.inst (Finset.Subset.refl _)))
    | list E n =>
      simp only [Ty.base] at hE hg
      subst hE
      exact value_moves (value_fits h (.list (.row (Finset.mem_singleton_self d)) le_rfl) hg)
        (.list (.inst (Finset.Subset.refl _)))
  · have hm := base_lift (τ := τ) hP hD he (E := T.base) fun d e => hE ⟨d, e⟩
    cases T with
    | item E => exact value_moves h (.item hm)
    | list E n => exact value_moves h (.list hm)

/-! ## Operators -/

theorem amount_item {Φ : Frame} {k : Amount} {q : ℚ} :
    ItemT P S σ μ τ Φ (amount k q) (.scalar k.kind) := by
  cases k
  · exact .number
  · exact .ratio

theorem exact_item {Φ : Frame} {k : Amount} {q : ℚ} {v : Value} (h : exact k q = .value v) :
    ItemT P S σ μ τ Φ v (.scalar k.kind) := by
  unfold exact at h
  split at h <;> cases h
  exact amount_item

theorem divided_item {Φ : Frame} {k : Amount} {q d : ℚ} {v : Value} (h : divided k q d = .value v) :
    ItemT P S σ μ τ Φ v (.scalar k.kind) := by
  unfold divided at h
  split at h
  · cases h
  · exact exact_item h

theorem stepped_item {Φ : Frame} {k : Amount} {f : ℚ → Int} {q d : ℚ} {v : Value}
    (h : stepped k f q d = .value v) : ItemT P S σ μ τ Φ v (.scalar k.kind) := by
  unfold stepped at h
  split at h
  · exact exact_item h
  · cases h

theorem approximate_item {Φ : Frame} {δ : Precision} {k : Amount} {op : Operator} {x y : ℚ}
    {v : Value} (h : approximate δ k op x y = .value v) : ItemT P S σ μ τ Φ v (.scalar k.kind) := by
  unfold approximate at h
  split_ifs at h <;> exact exact_item h

theorem dated_item {Φ : Frame} {d : Date} {v : Value} (h : dated d = .value v) :
    ItemT P S σ μ τ Φ v .date := by
  unfold dated at h
  split at h <;> cases h
  exact .date

theorem datedRange_item {Φ : Frame} {a b : Date} {v : Value} (h : datedRange a b = .value v) :
    ItemT P S σ μ τ Φ v (.range (.scalar .date)) := by
  unfold datedRange at h
  split at h <;> cases h
  exact .range (R := .scalar .date) .date .date

theorem shiftDuration_item {Φ : Frame} {d : Date} {q : ℚ} {v : Value}
    (h : shiftDuration d q = .value v) : ItemT P S σ μ τ Φ v .date := by
  unfold shiftDuration at h
  split at h
  · exact dated_item h
  · cases h

theorem shiftCalendar_item {Φ : Frame} {d : Date} {q : ℚ} {v : Value}
    (h : shiftCalendar d q = .value v) : ItemT P S σ μ τ Φ v .date := by
  unfold shiftCalendar at h
  split at h
  · split at h <;> cases h
    exact .date
  · cases h

theorem holds_boolean {b : Prop} [Decidable b] {v : Value} (h : holds b = .value v) :
    ∃ b, v = .boolean b := by
  cases h
  exact ⟨_, rfl⟩

theorem ordered_boolean {op : Operator} {o : Option Ordering} {v : Value}
    (h : ordered op o = some (.value v)) : ∃ b, v = .boolean b := by
  unfold ordered at h
  split at h <;> first | exact holds_boolean (Option.some.inj h) | cases h

theorem boolean_item {Φ : Frame} {v : Value} (h : ∃ b, v = .boolean b) :
    ItemT P S σ μ τ Φ v .boolean := by
  obtain ⟨b, rfl⟩ := h
  exact .boolean

/-- The operators that have a boolean. -/
def Deciding (op : Operator) : Prop := Comparison op ∨ op = .member

/-- A comparison and a membership have a boolean. -/
theorem deciding {δ : Precision} {op : Operator} {vs : List Value} {v : Value} (hc : Deciding op)
    (h : apply δ op vs = some (.value v)) : ∃ b, v = .boolean b := by
  unfold apply at h
  rcases Option.or_eq_some_iff.mp h with h | ⟨-, h⟩
  · rcases Option.or_eq_some_iff.mp h with h | ⟨-, h⟩
    · unfold applyApproximate at h
      split at h <;> first | (simp [Deciding, Comparison] at hc; done) | cases h
    · rcases Option.or_eq_some_iff.mp h with h | ⟨-, h⟩
      · unfold applyDates at h
        split at h <;> first
          | (simp [Deciding, Comparison] at hc; done)
          | exact holds_boolean (Option.some.inj h)
          | exact ordered_boolean h
          | cases h
          | (have h := Option.some.inj h
             split at h <;> first | exact holds_boolean h | cases h)
      · unfold applyPlain at h
        split at h <;> first
          | (simp [Deciding, Comparison] at hc; done)
          | exact holds_boolean (Option.some.inj h)
          | (unfold arithmetic at h
             split at h <;> first
              | (simp [Deciding, Comparison] at hc; done)
              | exact holds_boolean (Option.some.inj h)
              | cases h)
          | (unfold single at h
             split at h <;> first
              | (simp [Deciding, Comparison] at hc; done)
              | cases h)
          | cases h
  · unfold applyIndex at h
    split at h <;> first | (simp [Deciding, Comparison] at hc; done) | cases h

theorem deciding_applied {δ : Precision} {op : Operator} {vs : List Value} {v : Value}
    (hc : Deciding op) (h : applied δ op vs = some (.value v)) : ∃ b, v = .boolean b := by
  unfold applied at h
  split at h
  · simp [Deciding, Comparison] at hc
  · exact deciding hc h
  · exact deciding hc h

theorem span_calendar {δ : Precision} {a b : Date} {v : Value}
    (h : apply δ .spanCalendar [.range (.date a) (.date b)] = some (.value v)) :
    ∃ q, spanCalendar a b = some q ∧ v = .number q := by
  unfold apply at h
  rcases Option.or_eq_some_iff.mp h with h | ⟨-, h⟩
  · rcases Option.or_eq_some_iff.mp h with h | ⟨-, h⟩
    · cases h
    · rcases Option.or_eq_some_iff.mp h with h | ⟨-, h⟩
      · obtain ⟨q, hq, e⟩ := Option.map_eq_some_iff.mp h
        cases e
        exact ⟨q, hq, rfl⟩
      · cases h
  · cases h

/-- Values of amounts. -/
theorem numeric_item {Φ : Frame} {v : Value} {k : Kind} (hk : k.Numeric)
    (h : ItemT P S σ μ τ Φ v (.scalar k)) : ∃ a q, k = Amount.kind a ∧ v = amount a q := by
  rcases hk with rfl | rfl
  · cases h with | @number _ _ q => exact ⟨.number, q, rfl, rfl⟩
  · cases h with | @ratio _ _ q => exact ⟨.ratio, q, rfl, rfl⟩

theorem kind_inj {a b : Amount} (h : a.kind = b.kind) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

theorem one_value {Φ : Frame} {vs : List Value} {E : Base}
    (h : List.Forall₂ (ItemT P S σ μ τ Φ) vs [E]) : ∃ u, vs = [u] ∧ ItemT P S σ μ τ Φ u E := by
  cases h with | cons h h' => cases h'; exact ⟨_, rfl, h⟩

theorem two_values {Φ : Frame} {vs : List Value} {E E' : Base}
    (h : List.Forall₂ (ItemT P S σ μ τ Φ) vs [E, E']) :
    ∃ u u', vs = [u, u'] ∧ ItemT P S σ μ τ Φ u E ∧ ItemT P S σ μ τ Φ u' E' := by
  cases h with | cons h h' => cases h' with | cons h' h'' => cases h''; exact ⟨_, _, rfl, h, h'⟩

/-- 8.2: a primitive on operands of its table has a value of its result. -/
theorem table {Φ : Frame} {δ : Precision} {op : Operator} {Es : List Base} {E : Base}
    {vs : List Value} {v : Value} (ht : Table op Es E) (hv : List.Forall₂ (ItemT P S σ μ τ Φ) vs Es)
    (h : apply δ op vs = some (.value v)) : ItemT P S σ μ τ Φ v E := by
  cases ht with
  | additive ho hk =>
    obtain ⟨u, u', rfl, hu, hu'⟩ := two_values hv
    obtain ⟨a, q, rfl, rfl⟩ := numeric_item hk hu
    obtain ⟨b, q', e, rfl⟩ := numeric_item hk hu'
    cases kind_inj e
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl <;> cases a
    · exact exact_item (Option.some.inj h)
    · exact exact_item (Option.some.inj h)
    · exact exact_item (Option.some.inj h)
    · exact exact_item (Option.some.inj h)
    · exact divided_item (Option.some.inj h)
    · exact divided_item (Option.some.inj h)
  | product hk =>
    obtain ⟨u, u', rfl, hu, hu'⟩ := two_values hv
    cases hu
    obtain ⟨b, q', rfl, rfl⟩ := numeric_item hk hu'
    cases b
    · exact exact_item (Option.some.inj h)
    · exact exact_item (k := .number) (Option.some.inj h)
  | productLeft =>
    obtain ⟨u, u', rfl, hu, hu'⟩ := two_values hv
    cases hu
    cases hu'
    exact exact_item (k := .number) (Option.some.inj h)
  | productRatio =>
    obtain ⟨u, u', rfl, hu, hu'⟩ := two_values hv
    cases hu
    cases hu'
    exact exact_item (k := .ratio) (Option.some.inj h)
  | quotient hk hl =>
    obtain ⟨u, u', rfl, hu, hu'⟩ := two_values hv
    obtain ⟨a, q, rfl, rfl⟩ := numeric_item hk hu
    obtain ⟨b, q', rfl, rfl⟩ := numeric_item hl hu'
    cases a <;> cases b <;> exact divided_item (Option.some.inj h)
  | power hk hl =>
    obtain ⟨u, u', rfl, hu, hu'⟩ := two_values hv
    obtain ⟨a, q, rfl, rfl⟩ := numeric_item hk hu
    obtain ⟨b, q', rfl, rfl⟩ := numeric_item hl hu'
    cases a <;> cases b <;> exact approximate_item (Option.some.inj h)
  | absolute hk =>
    obtain ⟨u, rfl, hu⟩ := one_value hv
    obtain ⟨a, q, rfl, rfl⟩ := numeric_item hk hu
    cases a <;> (rw [← Outcome.value.inj (Option.some.inj h)]; exact amount_item)
  | rounding ho hk =>
    obtain ⟨u, rfl, hu⟩ := one_value hv
    obtain ⟨a, q, rfl, rfl⟩ := numeric_item hk hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl <;> cases a <;> exact stepped_item (Option.some.inj h)
  | stepping ho hk =>
    obtain ⟨u, u', rfl, hu, hu'⟩ := two_values hv
    obtain ⟨a, q, rfl, rfl⟩ := numeric_item hk hu
    obtain ⟨b, q', e, rfl⟩ := numeric_item hk hu'
    cases kind_inj e
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl <;> cases a <;> exact stepped_item (Option.some.inj h)
  | function ho =>
    obtain ⟨u, rfl, hu⟩ := one_value hv
    cases hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact approximate_item (k := .number) (Option.some.inj h)
  | ordering ho hk =>
    exact boolean_item (deciding (.inl (by simp at ho; simp [Comparison]; tauto)) h)
  | isBoolean => exact boolean_item (deciding (.inl (by simp [Comparison])) h)
  | isScalar => exact boolean_item (deciding (.inl (by simp [Comparison])) h)
  | not =>
    obtain ⟨u, rfl, hu⟩ := one_value hv
    cases hu
    rw [← Outcome.value.inj (Option.some.inj h)]
    exact .boolean
  | toNumber =>
    obtain ⟨u, rfl, hu⟩ := one_value hv
    cases hu
    rw [← Outcome.value.inj (Option.some.inj h)]
    exact .number
  | toRatio =>
    obtain ⟨u, rfl, hu⟩ := one_value hv
    cases hu
    rw [← Outcome.value.inj (Option.some.inj h)]
    exact .ratio
  | toTime =>
    obtain ⟨u, rfl, hu⟩ := one_value hv
    cases hu
    rw [← Outcome.value.inj (Option.some.inj h)]
    exact .time
  | textLength =>
    obtain ⟨u, rfl, hu⟩ := one_value hv
    cases hu
    rw [← Outcome.value.inj (Option.some.inj h)]
    exact .number
  | shift ho =>
    obtain ⟨u, u', rfl, hu, hu'⟩ := two_values hv
    cases hu
    cases hu'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · exact shiftDuration_item (Option.some.inj h)
    · exact shiftCalendar_item (Option.some.inj h)
  | span ho =>
    obtain ⟨u, rfl, hu⟩ := one_value hv
    cases hu with
    | range ha hb =>
      cases ha
      cases hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl
      · rw [← Outcome.value.inj (Option.some.inj h)]
        exact .number
      · obtain ⟨q, -, rfl⟩ := span_calendar h
        exact .number
  | spanTimes =>
    obtain ⟨u, rfl, hu⟩ := one_value hv
    cases hu with
    | range ha hb =>
      cases ha
      cases hb
      rw [← Outcome.value.inj (Option.some.inj h)]
      exact .number
  | calendar ho =>
    obtain ⟨u, rfl, hu⟩ := one_value hv
    cases hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl <;> exact datedRange_item (Option.some.inj h)

theorem base_item {Φ : Frame} {v : Value} {E : Base} (h : ItemT P S σ μ τ Φ v E) :
    ItemT P S σ μ τ Φ (base v) E.plain := by
  cases h with
  | boolean => exact .boolean
  | number => exact .number
  | ratio => exact .ratio
  | text => exact .text
  | date => exact .date
  | time => exact .time
  | measure => exact .number
  | intermediate => exact .number
  | range ha hb => exact .range ha hb
  | «instance» hi hd => exact .instance hi hd
  | row hi ht => exact .row hi ht
  | index hl hs hd hi hm hk => exact .index hl hs hd hi hm hk

theorem base_items {Φ : Frame} {vs : List Value} {Es : List Base}
    (h : List.Forall₂ (ItemT P S σ μ τ Φ) vs Es) :
    List.Forall₂ (ItemT P S σ μ τ Φ) (vs.map base) (Es.map Base.plain) := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (base_item h) ih

theorem table_plain {op : Operator} {Es : List Base} {E : Base} (h : Table op Es E) :
    Es.map Base.plain = Es := by
  cases h <;> rfl

theorem table_applied {δ : Precision} {op : Operator} {Es : List Base} {E : Base} {vs : List Value}
    (h : Table op Es E) : applied δ op vs = apply δ op (vs.map base) := by
  unfold applied
  split
  · cases h <;> simp_all
  · cases h <;> simp_all
  · rfl

theorem applied_table {Φ : Frame} {δ : Precision} {op : Operator} {Es : List Base} {E : Base}
    {vs : List Value} {v : Value} (ht : Table op (Es.map Base.plain) E)
    (hv : List.Forall₂ (ItemT P S σ μ τ Φ) vs Es) (h : applied δ op vs = some (.value v)) :
    ItemT P S σ μ τ Φ v E := by
  rw [table_applied ht] at h
  exact table ht (base_items hv) h

/-! ## Keys -/

theorem order_self {a : Value} {k : Kind} {Φ : Frame} (hk : k.Ordered)
    (h : ItemT P S σ μ τ Φ a (.scalar k)) {x : Scalar} (hx : scalar a = some x) :
    x.order x ≠ none := by
  cases h with
  | number => cases hx; simp [Scalar.order]
  | ratio => cases hx; simp [Scalar.order]
  | text => exact absurd rfl hk
  | date => cases hx; simp [Scalar.order]
  | time => cases hx; simp [Scalar.order]

theorem alike_self (x : Scalar) : x.Alike x := by cases x <;> trivial

theorem scalar_is {Φ : Frame} {v : Value} {E : Base} {kind : KeyKind} (h : ItemT P S σ μ τ Φ v E)
    (hk : E.key = some kind) {x : Scalar} (hx : scalar (base v) = some x) : ScalarIs x kind := by
  cases h with
  | boolean => cases hx; cases hk; exact .boolean
  | number => cases hx; cases hk; exact .number
  | ratio => cases hx; cases hk; exact .ratio
  | text => cases hx; cases hk; exact .text
  | date => cases hx; cases hk; exact .date
  | time => cases hx; cases hk; exact .time
  | measure => cases hx; cases hk; exact .measure
  | intermediate => cases hk
  | range => cases hk
  | «instance» => cases hk
  | row => cases hk
  | index => cases hk

theorem scalar_base {v : Value} {x : Scalar} (hx : scalar v = some x) :
    scalar (base v) = some x := by
  cases v <;> exact hx

/-- A value of a type that is a part of a key, as a part of a key. -/
theorem part_is {Γ : Scope} {Φ : Frame} {v : Value} {E : Base} {part : KeyPart} {q : Part}
    (hw : BaseIn P S Γ E) (h : ItemT P S σ μ τ Φ v E) (hp : E.IsPart part)
    (hq : Meaning.part (base v) = some q) : PartIs q part ∧ q.Comparable q := by
  obtain ⟨kind, range⟩ := part
  cases E with
  | range R =>
    obtain ⟨hk, hr⟩ := hp
    simp only at hk hr
    subst hr
    cases h with
    | @range _ _ a b _ ha hb =>
      simp only [base, Meaning.part, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.some.injEq] at hq
      obtain ⟨x, hx, y, hy, rfl⟩ := hq
      refine ⟨.range (scalar_is ha hk (scalar_base hx)) (scalar_is hb hk (scalar_base hy)), ?_⟩
      cases R with
      | scalar k => exact order_self hw ha hx
      | measure m =>
        cases ha with
        | measure =>
          cases hx
          simp [Part.Comparable, Scalar.order]
  | boolean =>
    obtain ⟨hk, hr⟩ := hp
    simp only at hk hr
    subst hr
    have hs : ∃ x, scalar (base v) = some x ∧ q = .one x := by
      cases h
      cases hq
      exact ⟨_, rfl, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hs
    exact ⟨.one (scalar_is h hk hx), alike_self x⟩
  | scalar k =>
    obtain ⟨hk, hr⟩ := hp
    simp only at hk hr
    subst hr
    have hs : ∃ x, scalar (base v) = some x ∧ q = .one x := by
      cases h <;> cases hq <;> exact ⟨_, rfl, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hs
    exact ⟨.one (scalar_is h hk hx), alike_self x⟩
  | measure m =>
    obtain ⟨hk, hr⟩ := hp
    simp only at hk hr
    subst hr
    have hs : ∃ x, scalar (base v) = some x ∧ q = .one x := by
      cases h
      cases hq
      exact ⟨_, rfl, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hs
    exact ⟨.one (scalar_is h hk hx), alike_self x⟩
  | intermediate => obtain ⟨hk, _⟩ := hp; cases hk
  | inst => obtain ⟨hk, _⟩ := hp; cases hk
  | row => obtain ⟨hk, _⟩ := hp; cases hk
  | index => obtain ⟨hk, _⟩ := hp; cases hk

theorem key_is {Γ : Scope} {Φ : Frame} {Es : List Base} {parts : List KeyPart}
    (hp : List.Forall₂ Base.IsPart Es parts) (hw : ∀ E ∈ Es, BaseIn P S Γ E) : ∀ {vs : List Value}
    {key : List Part}, List.Forall₂ (ItemT P S σ μ τ Φ) vs Es →
      (vs.map base).mapM part = some key →
      List.Forall₂ PartIs key parts ∧ ∀ q ∈ key, q.Comparable q := by
  induction hp with
  | nil =>
    intro vs key hv h
    cases hv
    simp only [List.map_nil, List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨.nil, by simp⟩
  | cons hp _ ih =>
    intro vs key hv h
    cases hv with
    | cons hu hv =>
      simp only [List.map_cons, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at h
      obtain ⟨q, hq, qs, hqs, rfl⟩ := h
      obtain ⟨h1, h2⟩ := part_is (hw _ List.mem_cons_self) hu hp hq
      obtain ⟨h3, h4⟩ := ih (fun E m => hw E (List.mem_cons_of_mem _ m)) hv hqs
      refine ⟨.cons h1 h3, fun r hr => ?_⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · exact h2
      · exact h4 r hr

theorem zip_self {α : Type} : ∀ {l : List α} {x : α × α}, x ∈ l.zip l → x.1 = x.2 ∧ x.1 ∈ l
  | [], x, h => by simp at h
  | a :: l, x, h => by
    rw [List.zip_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨rfl, List.mem_cons_self⟩
    · exact ⟨(zip_self h).1, List.mem_cons_of_mem _ (zip_self h).2⟩

theorem entry_item {Φ : Frame} {i : Instance} {ds : Finset Nat} {key : List Part}
    {parts : List KeyPart} {v : Value} (hi : InstT P S σ μ i) (hd : i.definition ∈ ds)
    (hk : List.Forall₂ PartIs key parts) (hc : ∀ q ∈ key, q.Comparable q)
    (h : entryOut i key = .value v) : ItemT P S σ μ τ Φ v (.index ds parts 1) := by
  unfold entryOut at h
  split at h <;> cases h
  refine .index (by simp) ?_ (List.pairwise_singleton _ _) (by simpa using hi) (by simpa using hd)
    (by simpa using hk)
  intro a ha b hb
  rw [List.mem_singleton.mp ha, List.mem_singleton.mp hb]
  intro x hx
  obtain ⟨e, hm⟩ := zip_self hx
  rw [← e]
  exact hc _ hm

theorem instance_of {Φ : Frame} {v : Value} {ds : Finset Nat} (h : ItemT P S σ μ τ Φ v (.inst ds)) :
    ∃ i, v = .instance i ∧ InstT P S σ μ i ∧ i.definition ∈ ds := by
  cases h with | «instance» hi hd => exact ⟨_, rfl, hi, hd⟩

theorem lookup_item {Φ : Frame} {ds : Finset Nat} {parts : List KeyPart} {n : Nat}
    {es : List (Instance × List Part)} {key : List Part} {v : Value}
    (hes : ItemT P S σ μ τ Φ (.index es) (.index ds parts n)) (h : lookupOut es key = .value v) :
    ItemT P S σ μ τ Φ v (.inst ds) := by
  unfold lookupOut at h
  split at h
  · split at h
    · rename_i e he
      cases h
      have hm := List.mem_of_find?_eq_some he
      cases hes with
      | index _ _ _ hi hd _ => exact .instance (hi _ hm) (hd _ hm)
    · cases h
  · cases h

/-! ## List operators -/

theorem kept_sub : ∀ (vs : List Value) (ls : List Thunk),
    (kept ls vs).length ≤ ls.length ∧ ∀ ℓ ∈ kept ls vs, ℓ ∈ ls
  | [], ls => by simp [kept]
  | v :: vs, ls => by
    obtain ⟨h1, h2⟩ := kept_sub vs (ls.drop 1)
    unfold kept
    split
    · rename_i e
      cases e
    · rename_i e
      cases e
      refine ⟨?_, fun ℓ hℓ => ?_⟩
      · rw [List.length_append, List.length_take]
        rw [List.length_drop] at h1
        omega
      · rcases List.mem_append.mp hℓ with h | h
        · exact List.mem_of_mem_take h
        · exact List.mem_of_mem_drop (h2 _ h)
    · rename_i e
      cases e
      refine ⟨?_, fun ℓ hℓ => List.mem_of_mem_drop (h2 _ hℓ)⟩
      rw [List.length_drop] at h1
      omega

theorem sorted_sub {descending : Bool} {ls : List Thunk} {keys : List Value} {v : Value}
    (h : sorted descending ls keys = .value v) :
    ∃ ls', v = .list ls' ∧ ls'.length ≤ ls.length ∧ ∀ ℓ ∈ ls', ℓ ∈ ls := by
  unfold sorted at h
  split at h <;> cases h
  have hp := fold_perm descending (keys.zip ls) []
  rw [List.append_nil] at hp
  refine ⟨_, rfl, ?_, fun ℓ hℓ => ?_⟩
  · rw [List.length_map, hp.length_eq, List.length_zip]
    omega
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hℓ
    exact (List.of_mem_zip (hp.mem_iff.mp hx)).2

/-- What holds of the first value and of a step holds of a fold. -/
theorem fold_all {δ : Precision} {op : Operator} {p : Value → Prop}
    (hs : ∀ a u b, p a → p u → apply δ op [a, u] = some (.value b) → p b) : ∀ {vs : List Value}
    {a v : Value}, p a → (∀ u ∈ vs, p u) → fold δ op a vs = some (.value v) → p v
  | [], a, v, ha, _, h => by
    unfold fold at h
    cases h
    exact ha
  | u :: vs, a, v, ha, hu, h => by
    unfold fold at h
    split at h
    · rename_i b hb
      exact fold_all hs (hs a u b ha (hu u List.mem_cons_self) hb)
        (fun w hw => hu w (List.mem_cons_of_mem _ hw)) h
    · rename_i hn
      exact absurd h (hn v)

theorem sum_item {Φ : Frame} {δ : Precision} {k : Amount} {vs : List Value} {v : Value}
    (hv : ∀ u ∈ vs, ItemT P S σ μ τ Φ u (.scalar k.kind))
    (h : fold δ .add (amount k 0) vs = some (.value v)) : ItemT P S σ μ τ Φ v (.scalar k.kind) :=
  fold_all (p := fun u => ItemT P S σ μ τ Φ u (.scalar k.kind))
    (fun _ _ _ ha hu hb => table
      (.additive (by simp) (by cases k <;> simp [Amount.kind, Kind.Numeric]))
      (.cons ha (.cons hu .nil)) hb) amount_item hv h

theorem product_item {Φ : Frame} {δ : Precision} {k : Amount} {vs : List Value} {v : Value}
    (hv : ∀ u ∈ vs, ItemT P S σ μ τ Φ u (.scalar k.kind))
    (h : fold δ .multiply (amount k 1) vs = some (.value v)) :
    ItemT P S σ μ τ Φ v (.scalar k.kind) := by
  refine fold_all (p := fun u => ItemT P S σ μ τ Φ u (.scalar k.kind))
    (fun _ _ _ ha hu hb => table ?_ (.cons ha (.cons hu .nil)) hb) amount_item hv h
  cases k
  · exact .product (.inl rfl)
  · exact .productRatio

theorem entries_of {Φ : Frame} {ds : Finset Nat} {parts : List KeyPart} {vs : List Value}
    (hv : ∀ u ∈ vs, ItemT P S σ μ τ Φ u (.index ds parts 1)) :
    (vs.flatMap entries).length ≤ vs.length ∧ ∀ e ∈ vs.flatMap entries,
      InstT P S σ μ e.1 ∧ e.1.definition ∈ ds ∧ List.Forall₂ PartIs e.2 parts := by
  induction vs with
  | nil => simp
  | cons u vs ih =>
    obtain ⟨h1, h2⟩ := ih fun w hw => hv w (List.mem_cons_of_mem _ hw)
    cases hv u List.mem_cons_self with
    | @index _ _ es _ _ _ hl _ _ hi hm hk =>
      rw [List.flatMap_cons]
      refine ⟨?_, fun e he => ?_⟩
      · simp only [List.length_append, List.length_cons, entries]
        omega
      · rcases List.mem_append.mp he with he | he
        · exact ⟨hi e he, hm e he, hk e he⟩
        · exact h2 e he

theorem index_item {Φ : Frame} {ds : Finset Nat} {parts : List KeyPart} {vs : List Value} {n : Nat}
    {v : Value} (hv : ∀ u ∈ vs, ItemT P S σ μ τ Φ u (.index ds parts 1)) (hn : vs.length ≤ n)
    (h : indexOut vs = .value v) : ItemT P S σ μ τ Φ v (.index ds parts n) := by
  obtain ⟨h1, h2⟩ := entries_of hv
  unfold indexOut at h
  split at h
  · rename_i hs
    split at h <;> cases h
    rename_i hd
    exact .index (h1.trans hn) hs hd (fun e he => (h2 e he).1) (fun e he => (h2 e he).2.1)
      fun e he => (h2 e he).2.2
  · cases h

theorem unique_item {Φ : Frame} {vs : List Value} {v : Value} (h : uniqueOut vs = .value v) :
    ItemT P S σ μ τ Φ v .boolean := by
  unfold uniqueOut at h
  split at h
  · unfold holds at h
    cases h
    exact .boolean
  · cases h

theorem first_sub {ls : List Thunk} {q : ℚ} {v : Value} (h : first ls q = .value v) :
    ∃ ls', v = .list ls' ∧ ls'.length ≤ ls.length ∧ ∀ ℓ ∈ ls', ℓ ∈ ls := by
  unfold first at h
  split at h <;> cases h
  exact ⟨_, rfl, by rw [List.length_take]; omega, fun _ hℓ => List.mem_of_mem_take hℓ⟩

theorem list_sub {Φ : Frame} {ls ls' : List Thunk} {E : Base} {n : Nat}
    (h : ValueT P S σ μ τ Φ (.list ls) (.list E n)) (hl : ls'.length ≤ ls.length)
    (hm : ∀ ℓ ∈ ls', ℓ ∈ ls) : ValueT P S σ μ τ Φ (.list ls') (.list E n) := by
  cases h with | list hn ht => exact .list (hl.trans hn) fun ℓ hℓ => ht ℓ (hm ℓ hℓ)

/-! ## Ranges, measures and request values -/

theorem ranged_item {Φ : Frame} {R : EndType} {a b v : Value}
    (ha : ItemT P S σ μ τ Φ a (EndType.base R)) (hb : ItemT P S σ μ τ Φ b (EndType.base R))
    (h : ranged a b = .value v) : ItemT P S σ μ τ Φ v (.range R) := by
  unfold ranged at h
  split at h <;> cases h
  · exact .range hb ha
  · exact .range ha hb

theorem measured_value {X : MeasureOf} {W : List (Nat × Thunk)} {o : Option Outcome} {v : Value}
    (h : measured X W o = some (.value v)) :
    ∃ q, o = some (.value (.number q)) ∧ v = .measure q X W := by
  unfold measured at h
  split at h <;> cases h
  exact ⟨_, rfl, rfl⟩

theorem wrapped_value {δ : Precision} {Φ : Frame} {op : Operator} {X : MeasureOf}
    {η : List (Nat × Taken Term)} {vs : List Value} {v : Value}
    (h : wrapped δ Φ op X η vs = some (.value v)) : ∃ W q, Φ.taken vs η = some W ∧
      applied δ op vs = some (.value (.number q)) ∧ v = .measure q X W := by
  obtain ⟨W, hW, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨q, hq, rfl⟩ := measured_value h
  exact ⟨W, q, hW, hq, rfl⟩

theorem summed_value {δ : Precision} {Φ : Frame} {F : Nat} {η : List (Nat × Taken Term)}
    {vs : List Value} {v : Value} (h : summed δ Φ F η vs = some (.value v)) :
    ∃ W q, Φ.taken [] η = some W ∧
      fold δ .add (.number 0) (vs.map base) = some (.value (.number q)) ∧
      v = .measure q (.family F) W := by
  obtain ⟨W, hW, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨q, hq, rfl⟩ := measured_value h
  exact ⟨W, q, hW, hq, rfl⟩

theorem inUnit_value {X : MeasureOf} {W : List (Nat × Thunk)} {n scale : ℚ} {v : Value}
    (h : inUnit X W n scale = .value v) :
    v = .measure (n * scale) X W ∧ 0 < scale ∧ Fits (n * scale) := by
  unfold inUnit at h
  split at h
  · rename_i hs
    split at h <;> cases h
    exact ⟨rfl, hs, by assumption⟩
  · cases h

theorem magnitudeIn_value {q scale : ℚ} {v : Value} (h : magnitudeIn q scale = .value v) :
    v = .number (q / scale) ∧ Fits (q / scale) := by
  unfold magnitudeIn at h
  split at h
  · split at h <;> cases h
    exact ⟨rfl, by assumption⟩
  · cases h

theorem onScale_value {x : Except Cause ℚ} {f : ℚ → Outcome} {v : Value}
    (h : onScale x f = .value v) : ∃ s, f s = .value v := by
  unfold onScale at h
  split at h
  · exact ⟨_, h⟩
  · cases h

/-! ## Owners of measures -/

/-- The owners that a descriptor takes are of its families, in its order. -/
theorem taken_keys {Φ : Frame} {vs : List Value} : ∀ {η : List (Nat × Taken Term)}
    {W : List (Nat × Thunk)}, Φ.taken vs η = some W → (W.map (·.1)).Sublist (η.map (·.1))
  | [], W, h => by
    simp only [Frame.taken, Option.some.injEq] at h
    subst h
    exact .slnil
  | (G, .operand j) :: η, W, h => by
    simp only [Frame.taken, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨ℓ, -, W', h, rfl⟩ := h
    exact (taken_keys h).cons_cons G
  | (G, .named ω) :: η, W, h => by
    simp only [Frame.taken, Option.map_eq_some_iff] at h
    obtain ⟨W', h, rfl⟩ := h
    exact (taken_keys h).cons_cons G
  | (G, .several) :: η, W, h => by
    simp only [Frame.taken] at h
    exact (taken_keys h).cons G

/-- Every owner that is taken is that of an operand, or is named. -/
theorem taken_from {Φ : Frame} {vs : List Value} : ∀ {η : List (Nat × Taken Term)}
    {W : List (Nat × Thunk)}, Φ.taken vs η = some W → ∀ x ∈ W,
      (∃ j, (x.1, Taken.operand j) ∈ η ∧ vs[j]?.bind (·.owner x.1) = some x.2) ∨
        ∃ ω, (x.1, Taken.named ω) ∈ η ∧ x.2 = .term Φ ω
  | [], W, h, x, hx => by
    simp only [Frame.taken, Option.some.injEq] at h
    subst h
    cases hx
  | (G, .operand j) :: η, W, h, x, hx => by
    simp only [Frame.taken, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨ℓ, hℓ, W', h, rfl⟩ := h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact .inl ⟨j, List.mem_cons_self, Option.bind_eq_some_iff.mpr hℓ⟩
    · rcases taken_from h x hx with ⟨k, hk, e⟩ | ⟨ω, hω, e⟩
      · exact .inl ⟨k, List.mem_cons_of_mem _ hk, e⟩
      · exact .inr ⟨ω, List.mem_cons_of_mem _ hω, e⟩
  | (G, .named ω) :: η, W, h, x, hx => by
    simp only [Frame.taken, Option.map_eq_some_iff] at h
    obtain ⟨W', h, rfl⟩ := h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact .inr ⟨ω, List.mem_cons_self, rfl⟩
    · rcases taken_from h x hx with ⟨k, hk, e⟩ | ⟨ω, hω, e⟩
      · exact .inl ⟨k, List.mem_cons_of_mem _ hk, e⟩
      · exact .inr ⟨ω, List.mem_cons_of_mem _ hω, e⟩
  | (G, .several) :: η, W, h, x, hx => by
    simp only [Frame.taken] at h
    rcases taken_from h x hx with ⟨k, hk, e⟩ | ⟨ω, hω, e⟩
    · exact .inl ⟨k, List.mem_cons_of_mem _ hk, e⟩
    · exact .inr ⟨ω, List.mem_cons_of_mem _ hω, e⟩

/-- A family for which the descriptor names an operand or a term has an owner. -/
theorem taken_has {Φ : Frame} {vs : List Value} : ∀ {η : List (Nat × Taken Term)}
    {W : List (Nat × Thunk)}, Φ.taken vs η = some W → ∀ G t, (G, t) ∈ η → t ≠ .several →
      G ∈ W.map (·.1)
  | [], _, _, G, t, hm, _ => by cases hm
  | (H, .operand j) :: η, W, h, G, t, hm, ht => by
    simp only [Frame.taken, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨ℓ, -, W', h, rfl⟩ := h
    rcases List.mem_cons.mp hm with e | hm
    · cases e
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (taken_has h G t hm ht)
  | (H, .named ω) :: η, W, h, G, t, hm, ht => by
    simp only [Frame.taken, Option.map_eq_some_iff] at h
    obtain ⟨W', h, rfl⟩ := h
    rcases List.mem_cons.mp hm with e | hm
    · cases e
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (taken_has h G t hm ht)
  | (H, .several) :: η, W, h, G, t, hm, ht => by
    simp only [Frame.taken] at h
    rcases List.mem_cons.mp hm with e | hm
    · cases e
      exact absurd rfl ht
    · exact taken_has h G t hm ht

/-- The owners that a measure type of a frame may have: with them every number is a value of it. -/
def Sizes (P : Program) (S : Signature) (σ : Request) (μ : Mode) (τ : ℕ∞) (Φ : Frame)
    (m : MeasureType) (W : List (Nat × Thunk)) : Prop :=
  ∀ q, ItemT P S σ μ τ Φ (.measure q (.family m.family) W) (.measure m)

/-- A measure with owners as the origins of a well-formed type say: every owner is a thunk of an
instance of the definitions of a path. -/
theorem made_item {Φ : Frame} {Γ : Scope} {q : ℚ} {X : MeasureOf} {U : Finset Nat}
    {O : Nat → Origin} {W : List (Nat × Thunk)} (hw : BaseIn P S Γ (X.type U O))
    (ha : (W.map (·.1)).Pairwise (· < ·))
    (ht : ∀ x ∈ W, ∃ π ds, O x.1 = .one π ds ∧ ThunkT P S σ μ τ Φ x.2 (.item (.inst ds)))
    (ho : ∀ G, OwnedT P σ τ Φ (O G) (ownerOf W G)) :
    ItemT P S σ μ τ Φ (.measure q X W) (X.type U O) := by
  let among : Nat → Finset Nat := fun G =>
    match O G with
    | .one _ ds => ds
    | _ => ∅
  have path : ∀ G π ds, O G = .one π ds → among G = ds := fun G π ds h => by simp only [among, h]
  have typed : ∀ x ∈ W, ThunkT P S σ μ τ Φ x.2 (.item (.inst (among x.1))) := by
    intro x hx
    obtain ⟨π, ds, e, h⟩ := ht x hx
    rwa [path _ _ _ e]
  have within : ∀ x ∈ W, ∀ π ds, O x.1 = .one π ds → among x.1 ⊆ ds := by
    intro x _ π ds h
    rw [path _ _ _ h]
  cases X with
  | family F =>
    have hw : MeasureIn P Γ ⟨F, U, O⟩ := hw
    refine .measure (m := ⟨F, U, O⟩) among ha (fun x hx => ?_) typed (fun x hx f hf => ?_) within ho
    · obtain ⟨π, ds, e, -⟩ := ht x hx
      exact hw.reached x.1 (by change O x.1 ≠ _; rw [e]; simp)
    · obtain ⟨π, ds, e, -⟩ := ht x hx
      rw [path _ _ _ e] at hf
      have := hw.origins x.1
      change OriginIn P Γ x.1 _ (O x.1) at this
      rw [e] at this
      exact this.2.2 f hf
  | dimension d =>
    have hw : IntermediateIn P S Γ d O := hw
    refine .intermediate among ha typed (fun x hx f hf => ?_) within ho
    obtain ⟨π, ds, e, -⟩ := ht x hx
    rw [path _ _ _ e] at hf
    have := hw.origins x.1
    rw [e] at this
    exact (this.2.2 f hf).1

/-- A term that a measure names as an owner, in its frame. -/
theorem named_owner {Φ : Frame} {Γ : Scope} {ω : Term} {o : Origin} (hf : FrameT P S σ μ τ Φ Γ)
    (h : OriginOf P S Γ (some ω) o) : ∃ π ds, o = .one π ds ∧
      ThunkT P S σ μ τ Φ (.term Φ ω) (.item (.inst ds)) ∧
      OwnedT P σ τ Φ o (some (.term Φ ω)) := by
  obtain ⟨π, ds, rfl, hπ, ht⟩ := origin_some h
  refine ⟨_, _, rfl, .term hf ht (native_path hπ) (moves_refl _ _), _, rfl, fun _ o => ?_⟩
  rw [path_spells hπ]
  exact ⟨fun h => by cases h; assumption, .term⟩

/-- 7.11: the owners that a measure literal names are those of its type. -/
theorem quantity_sizes {Φ : Frame} {Γ : Scope} {n : ℚ} {F u : Nat} {ω : List (Nat × Term)} {T : Ty}
    (hf : FrameT P S σ μ τ Φ Γ) (hr : RuleType P S Γ (.quantity n F u ω) T)
    (hw : WellFormed P S Γ T) (q : ℚ) :
    ValueT P S σ μ τ Φ (.measure q (.family F) (Φ.named ω)) T := by
  cases hr with
  | @quantity _ _ _ _ U _ O _ _ ascending _ origins _ =>
    have keys : (Φ.named ω).map (·.1) = ω.map (·.1) := by
      unfold Frame.named
      rw [List.map_map]
      rfl
    have owner : ∀ G, ownerOf (Φ.named ω) G = (ownerOf ω G).map (Thunk.term Φ) :=
      fun G => ownerOf_map (Thunk.term Φ) G ω
    refine .item (made_item (X := .family F) (U := U) (O := O) hw (keys ▸ ascending)
      (fun x hx => ?_) fun G => ?_)
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      have named := origins y.1
      rw [ownerOf_some ascending (a := y.2) hy] at named
      obtain ⟨π, ds, e, ht, -⟩ := named_owner hf named
      exact ⟨π, ds, e, ht⟩
    · rw [owner]
      have named := origins G
      cases h : ownerOf ω G with
      | none =>
        rw [h] at named
        generalize O G = o at named ⊢
        cases named
        rfl
      | some t =>
        rw [h] at named
        obtain ⟨-, -, -, -, owned⟩ := named_owner hf named
        exact owned

/-- An owner of a value of a type with a path for its family. -/
theorem item_owner {Φ : Frame} {v : Value} {E : Base} {G : Nat} {ℓ : Thunk} {π : Path}
    {ds : Finset Nat} (h : ItemT P S σ μ τ Φ v E) (hℓ : v.owner G = some ℓ)
    (ho : E.origins G = .one π ds) :
    ThunkT P S σ μ τ Φ ℓ (.item (.inst ds)) ∧ OwnedT P σ τ Φ (.one π ds) (some ℓ) := by
  cases h with
  | measure among _ _ typed _ within owned =>
    have hm := ownerOf_mem hℓ
    have owned := owned G
    change ownerOf _ G = some ℓ at hℓ
    simp only [Base.origins] at ho
    rw [ho, hℓ] at owned
    exact ⟨thunk_inst (typed _ hm) (within _ hm π ds ho), owned⟩
  | intermediate among _ typed _ within owned =>
    have hm := ownerOf_mem hℓ
    have owned := owned G
    change ownerOf _ G = some ℓ at hℓ
    simp only [Base.origins] at ho
    rw [ho, hℓ] at owned
    exact ⟨thunk_inst (typed _ hm) (within _ hm π ds ho), owned⟩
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

/-- 7.11: a primitive whose result is a measure has a value of its type. -/
theorem wrapped_item {Φ : Frame} {Γ : Scope} {δ : Precision} {op : Operator} {X : MeasureOf}
    {η : List (Nat × Taken Term)} {Es : List Base} {U : Finset Nat} {O : Nat → Origin}
    {vs : List Value} {v : Value} (hf : FrameT P S σ μ τ Φ Γ)
    (hv : List.Forall₂ (ItemT P S σ μ τ Φ) vs Es) (ho : ResultOrigins P X η Es O)
    (hn : ∀ G ω, (G, Taken.named ω) ∈ η → OriginOf P S Γ (some ω) (O G))
    (hw : BaseIn P S Γ (X.type U O)) (h : wrapped δ Φ op X η vs = some (.value v)) :
    ItemT P S σ μ τ Φ v (X.type U O) := by
  obtain ⟨W, q, hW, -, rfl⟩ := wrapped_value h
  have ascending : (W.map (·.1)).Pairwise (· < ·) := ho.ascending.sublist (taken_keys hW)
  -- What an owner that is taken is.
  have taken : ∀ x ∈ W, ∃ π ds, O x.1 = .one π ds ∧
      ThunkT P S σ μ τ Φ x.2 (.item (.inst ds)) ∧ OwnedT P σ τ Φ (O x.1) (some x.2) := by
    intro x hx
    rcases taken_from hW x hx with ⟨j, hj, e⟩ | ⟨ω, hω, e⟩
    · obtain ⟨π, ds, hO, ⟨E, hE, has⟩, all⟩ := ho.operand x.1 j hj
      obtain ⟨u, hu, e⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨hjv, rfl⟩ := List.getElem?_eq_some_iff.mp hu
      obtain ⟨hjE, rfl⟩ := List.getElem?_eq_some_iff.mp hE
      have typed : ItemT P S σ μ τ Φ vs[j] Es[j] := hv.get hjv hjE
      obtain ⟨ds', path, sub⟩ := all _ (List.getElem_mem hjE) has
      obtain ⟨ht, owned⟩ := item_owner typed e path
      refine ⟨π, ds, hO, thunk_inst ht sub, ?_⟩
      rw [hO]
      exact owned
    · obtain ⟨π, ds, hO, ht, owned⟩ := named_owner hf (hn x.1 ω hω)
      exact ⟨π, ds, hO, e ▸ ht, e ▸ owned⟩
  refine made_item hw ascending (fun x hx => ?_) fun G => ?_
  · obtain ⟨π, ds, hO, ht, -⟩ := taken x hx
    exact ⟨π, ds, hO, ht⟩
  by_cases hG : G ∈ η.map (·.1)
  · obtain ⟨⟨H, t⟩, ht, rfl⟩ := List.mem_map.mp hG
    by_cases hs : t = .several
    · subst hs
      rw [ho.several _ ht]
      trivial
    · obtain ⟨x, hx, e⟩ := List.mem_map.mp (taken_has hW _ t ht hs)
      obtain ⟨-, -, -, -, owned⟩ := taken x hx
      rw [ownerOf_some ascending (a := x.2) (e ▸ hx), ← e]
      exact owned
  · rw [ho.absent G hG, ownerOf_none fun h => hG ((taken_keys hW).subset h)]
    rfl

/-- 7.10: a sum of measures has a value of its type. -/
theorem summed_item {Φ : Frame} {Γ : Scope} {δ : Precision} {F : Nat}
    {η : List (Nat × Taken Term)} {U : Finset Nat} {O' O : Nat → Origin} {vs : List Value}
    {v : Value} (hf : FrameT P S σ μ τ Φ Γ) (ho : SumOrigins η O' O)
    (hn : ∀ G ω, (G, Taken.named ω) ∈ η → OriginOf P S Γ (some ω) (O G))
    (hw : MeasureIn P Γ ⟨F, U, O⟩) (h : summed δ Φ F η vs = some (.value v)) :
    ItemT P S σ μ τ Φ v (.measure ⟨F, U, O⟩) := by
  obtain ⟨W, q, hW, -, rfl⟩ := summed_value h
  have ascending : (W.map (·.1)).Pairwise (· < ·) := ho.ascending.sublist (taken_keys hW)
  have taken : ∀ x ∈ W, ∃ π ds, O x.1 = .one π ds ∧
      ThunkT P S σ μ τ Φ x.2 (.item (.inst ds)) ∧ OwnedT P σ τ Φ (O x.1) (some x.2) := by
    intro x hx
    rcases taken_from hW x hx with ⟨j, hj, -⟩ | ⟨ω, hω, e⟩
    · exact absurd hj (ho.operand x.1 j)
    · obtain ⟨π, ds, hO, ht, owned⟩ := named_owner hf (hn x.1 ω hω)
      exact ⟨π, ds, hO, e ▸ ht, e ▸ owned⟩
  refine made_item (X := .family F) (U := U) (O := O) hw ascending (fun x hx => ?_) fun G => ?_
  · obtain ⟨π, ds, hO, ht, -⟩ := taken x hx
    exact ⟨π, ds, hO, ht⟩
  by_cases hG : G ∈ η.map (·.1)
  · obtain ⟨⟨H, t⟩, ht, rfl⟩ := List.mem_map.mp hG
    by_cases hs : t = .several
    · subst hs
      rw [ho.several _ ht]
      trivial
    · obtain ⟨x, hx, e⟩ := List.mem_map.mp (taken_has hW _ t ht hs)
      obtain ⟨-, -, -, -, owned⟩ := taken x hx
      rw [ownerOf_some ascending (a := x.2) (e ▸ hx), ← e]
      exact owned
  · rw [(ho.absent G hG).2, ownerOf_none fun h => hG ((taken_keys hW).subset h)]
    rfl

theorem rangeOut_value {o o' : Outcome} {v : Value} (h : rangeOut o o' = .value v) :
    ∃ a b, o = .value a ∧ o' = .value b ∧ ranged a b = .value v := by
  cases o with
  | veto m => cases h
  | waits N => cases h
  | value a =>
    cases o' with
    | value b => exact ⟨a, b, rfl, rfl, h⟩
    | veto m => cases h
    | waits N => cases h

/-- A request value that is no list, in a frame of its instance. -/
theorem given_item {Φ : Frame} {offset : Int} {F : Nat} {W : List (Nat × Thunk)}
    {scale : Nat → Except Cause ℚ} : ∀ {g : GivenItem} {E : Base} {v : Value}, ItemShape P g E →
      (∀ m, E.measured = some m → m.family = F ∧ Sizes P S σ μ τ Φ m W) →
      itemOut offset F W scale g = .value v → ItemT P S σ μ τ Φ v E := by
  intro g
  induction g with
  | value u =>
    intro E v hs hm h
    unfold itemOut at h
    cases h
    cases hs with
    | boolean => exact .boolean
    | number => exact .number
    | ratio => exact .ratio
    | text => exact .text
  | magnitude n u =>
    intro E v hs hm h
    unfold itemOut at h
    obtain ⟨scale, h⟩ := onScale_value h
    obtain ⟨rfl, -, -⟩ := inUnit_value h
    cases hs with
    | magnitude =>
      obtain ⟨rfl, hz⟩ := hm _ rfl
      exact hz _
  | date d written =>
    intro E v hs hm h
    unfold itemOut at h
    cases h
    cases hs with | date => exact .date
  | time t written =>
    intro E v hs hm h
    unfold itemOut at h
    cases h
    cases hs with | time => exact .time
  | range a b iha ihb =>
    intro E v hs hm h
    unfold itemOut at h
    cases hs with
    | @range _ _ R ha hb =>
      have hm' : ∀ m, (EndType.base R).measured = some m →
          m.family = F ∧ Sizes P S σ μ τ Φ m W := by
        intro m e
        refine hm m ?_
        cases R with
        | scalar => cases e
        | measure => exact e
      obtain ⟨x, y, hx, hy, h⟩ := rangeOut_value h
      exact ranged_item (iha ha hm' hx) (ihb hb hm' hy) h

theorem listOf_value : ∀ {os : List Outcome} {v : Value}, listOf os = .value v →
    ∃ vs : List Value, os = vs.map .value ∧ v = .list (vs.map .ready)
  | [], v, h => by
    unfold listOf at h
    cases h
    exact ⟨[], rfl, rfl⟩
  | .veto m :: os, v, h => by
    unfold listOf at h
    cases h
  | .waits N :: os, v, h => by
    unfold listOf at h
    cases h
  | .value u :: os, v, h => by
    unfold listOf at h
    split at h
    · rename_i ls hl
      cases h
      obtain ⟨vs, rfl, e⟩ := listOf_value hl
      cases e
      exact ⟨u :: vs, rfl, rfl⟩
    · rename_i hn
      obtain ⟨vs, -, e⟩ := listOf_value h
      exact absurd (h.trans (by rw [e])) (hn _)

/-- A request value, in a frame of its instance. -/
theorem given_typed {Φ : Frame} {offset : Int} {F : Nat} {W : List (Nat × Thunk)}
    {scale : Nat → Except Cause ℚ} {g : Given} {T : Ty} {v : Value} (hs : Shape P g T)
    (hm : ∀ m, T.base.measured = some m → m.family = F ∧ Sizes P S σ μ τ Φ m W)
    (h : givenOut offset F W scale g = some (.value v)) : ValueT P S σ μ τ Φ v T := by
  cases hs with
  | item hi =>
    exact .item (given_item hi hm (Option.some.inj h))
  | @list items E n _ _ hl hi =>
    obtain ⟨vs, e, rfl⟩ := listOf_value (Option.some.inj h)
    have hlen := congrArg List.length e
    simp only [List.length_map] at hlen
    refine .list (by rw [List.length_map]; omega) fun ℓ hℓ => ?_
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hℓ
    have : Outcome.value u ∈ items.map (itemOut offset F W scale) := by
      rw [e]
      exact List.mem_map.mpr ⟨u, hu, rfl⟩
    obtain ⟨x, hx, hxu⟩ := List.mem_map.mp this
    refine .ready (fun _ es e => ?_) (.item (given_item (hi x hx) hm hxu))
    have typed := given_item (hi x hx) hm hxu
    rw [e] at typed
    cases typed
    cases hi x hx
  | rows => cases h

/-! ## What gives a parameter its outcome -/

/-- What binds a parameter is a typed term, or a veto term. -/
theorem argument_typed (hP : ProgramTyped P S) {i : Instance} {x : Nat} {Φ : Frame} {t : Term}
    (hi : InstT P S σ μ i) (ha : i.argument x = some (Φ, t)) :
    (∃ τ Γ, TermT P S σ μ τ Φ Γ t (S.parameter i.definition x) ∧
      MovesT P σ τ ⊤ Φ i.frame (S.parameter i.definition x) (S.parameter i.definition x)) ∨
    (IsVeto t ∧ ∃ τ Γ, FrameT P S σ μ τ Φ Γ) := by
  cases i with
  | root f => cases ha
  | row i l j f => cases ha
  | applied caller f n arguments providers =>
    have hi' := hi
    cases inst_view hi with
    | applied hΦ ht hn =>
      have hA := application ht
      simp only [Instance.argument, Option.map_eq_some_iff] at ha
      obtain ⟨⟨y, literal, s⟩, hs, e⟩ := ha
      have hm := List.mem_of_find?_eq_some hs
      have hy : y = x := by simpa using List.find?_some hs
      subst hy
      have hp : Native P _ s := native_part hn
        (List.mem_append_left _ (List.mem_map.mpr ⟨_, hm, rfl⟩))
      cases literal with
      | true =>
        cases e
        obtain ⟨hl, L, hT⟩ := hA.literal _ _ hm
        exact .inl ⟨⊤, _, ⟨frame_of hi' rfl rfl, hT, native_literal hl hT⟩, moves_refl _ _⟩
      | false =>
        cases e
        by_cases hv : IsVeto s
        · exact .inr ⟨hv, _, _, hΦ⟩
        · obtain ⟨L, hT⟩ := hA.argument _ _ hm hv
          obtain ⟨D, hD, hx⟩ := hA.within _ _ _ hm
          have isType := ((hP.definitions _ D hD).parameters _ _
            (List.getElem?_eq_getElem hx)).isType
          exact .inl ⟨_, _, ⟨frame_at hΦ L, hT, hp⟩,
            moves_free ⟨hA.free _ _ _ hm, hA.pathless _ _ hm hv⟩ isType⟩

/-- A typed site of a veto term. -/
theorem veto_typed {Φ : Frame} {Γ : Scope} {t : Term} (hv : IsVeto t) (h : FrameT P S σ μ τ Φ Γ) :
    TermT P S σ μ τ Φ Γ t (.item .boolean) := by
  obtain ⟨message, rfl⟩ := hv
  exact ⟨h, .fits (T' := .item .boolean) (.veto trivial) trivial (fits_refl _) trivial,
    native_veto⟩

theorem veto_outcome {Φ Φ' : Frame} {t : Term} {o : Outcome} {T : Ty} (hv : IsVeto t)
    (h : Evaluates P σ Φ t o) : OutcomeT P S σ μ τ Φ' o T := by
  obtain ⟨message, rfl⟩ := hv
  intro v e
  subst e
  cases h

/-- Sound in a frame: what is typed has an outcome of its type. -/
def Agrees (P : Program) (S : Signature) (σ : Request) (Φ : Frame) (t : Term) (o : Outcome) :
    Prop :=
  ∀ μ τ Γ T, TermT P S σ μ τ Φ Γ t T → OutcomeT P S σ μ τ Φ o T

theorem gives_argument (hP : ProgramTyped P S) {i : Instance} {x : Nat} {Φ : Frame} {t : Term}
    {o : Outcome} (hi : InstT P S σ μ i) (ha : i.argument x = some (Φ, t))
    (he : Evaluates P σ Φ t o) (ih : Agrees P S σ Φ t o) :
    OutcomeT P S σ μ ⊤ i.frame o (S.parameter i.definition x) := by
  rcases argument_typed hP hi ha with ⟨τ, Γ, ht, hm⟩ | ⟨hv, -⟩
  · exact fun v e => value_moves (ih _ _ Γ _ ht v e) hm
  · exact veto_outcome hv he

/-- What is given and is not invalid has the shape of the type of its parameters. -/
theorem shaped (hσ : RequestTyped P S σ) {k : Key} {g : Given} {T : Ty} (hg : σ k = some g)
    (hT : Constrains P S k T) (h : g ≠ .invalid) : Shape P g T :=
  (hσ.shaped k g T hg hT).resolve_left h

theorem gives_request (hP : ProgramTyped P S) (hσ : RequestTyped P S σ) {i : Instance}
    {D : Definition} {x : Nat} {p : Parameter} {offset : Int} {g : Given} {o : Outcome}
    (hi : InstT P S σ μ i) (hD : P.definitionOf i = some D) (hp : D.parameters[x]? = some p)
    (ha : i.argument x = none) (hg : σ (i.path ++ [.label p.label]) = some g)
    (hm : p.measure = none) (h : givenOut offset 0 [] (fun _ => .ok 0) g = some o) :
    OutcomeT P S σ μ ⊤ i.frame o (S.parameter i.definition x) := by
  intro v e
  subst e
  have hf := ((hP.definitions _ D hD).parameters x p hp).fits
  refine given_typed (shaped hσ hg (constrained hi hD hp ha) ?_) (fun m hm' => ?_) h
  · rintro rfl
    cases h
  obtain ⟨ω, hω⟩ := hf.measures m hm'
  cases hm.symm.trans hω

/-- The family of the measures of a parameter, and the owners that a request value of it has. -/
theorem parameter_sizes (hP : ProgramTyped P S) {i : Instance} {D : Definition} {x : Nat}
    {p : Parameter} {F : Nat} {ω : List (Nat × Term)} (hi : InstT P S σ μ i)
    (hD : P.definitionOf i = some D) (hp : D.parameters[x]? = some p)
    (hm : p.measure = some (F, ω)) :
    ∃ m, (S.parameter i.definition x).base.measured = some m ∧ m.family = F ∧
      Sizes P S σ μ ⊤ i.frame m (i.frame.named ω) := by
  have typed := (hP.definitions _ D hD).parameters x p hp
  have hf := typed.fits
  cases hT : (S.parameter i.definition x).base.measured with
  | none => cases hm.symm.trans (hf.plain hT)
  | some m =>
    obtain ⟨ω', hω⟩ := hf.measures m hT
    cases hm.symm.trans hω
    refine ⟨m, rfl, rfl, fun q => ?_⟩
    have ascending := hf.ascending _ _ hm
    have keys : (i.frame.named ω).map (·.1) = ω.map (·.1) := by
      unfold Frame.named
      rw [List.map_map]
      rfl
    have formed : MeasureIn P (.of i.definition) m := measured_in (base_in typed.wellFormed) hT
    -- Every owner term of the parameter spells a path of its type.
    have spelled : ∀ G t, (G, t) ∈ ω → ∃ π ds, m.origins G = .one π ds ∧
        ThunkT P S σ μ ⊤ i.frame (.term i.frame t) (.item (.inst ds)) ∧
        OwnedT P σ ⊤ i.frame (m.origins G) (some (.term i.frame t)) := by
      intro G t ht
      obtain ⟨π, ds, hO, hπ, L, -, htyped⟩ := hf.spelled m _ ω G t hT hm ht
      have origin : OriginOf P S (.of i.definition) (some t) (.one π ds) := .path hπ htyped
      obtain ⟨π', ds', e, hthunk, owned⟩ := named_owner (frame_of hi rfl rfl) origin
      cases e
      exact ⟨π, ds, hO, hthunk, hO ▸ owned⟩
    refine made_item (X := .family m.family) (U := m.units) (O := m.origins) formed
      (keys ▸ ascending) (fun y hy => ?_) fun G => ?_
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      obtain ⟨π, ds, hO, ht, -⟩ := spelled z.1 z.2 hz
      exact ⟨π, ds, hO, ht⟩
    · rw [show i.frame.named ω = ω.map (fun x => (x.1, Thunk.term i.frame x.2)) from rfl,
        ownerOf_map (Thunk.term i.frame) G ω]
      cases h : ownerOf ω G with
      | none =>
        cases hO : m.origins G with
        | none => rfl
        | several => trivial
        | one π ds =>
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (hf.named m _ ω G π ds hT hm hO)
          rw [ownerOf_some ascending (a := y.2) hy] at h
          cases h
      | some t =>
        obtain ⟨-, -, -, -, owned⟩ := spelled G t (ownerOf_mem h)
        exact owned

/-! ## Limits (3.1, 3.4, 8.2) -/

/-- A literal is within the limits. -/
def Allowed : Term → Prop
  | .number q => Fits q
  | .ratio q => Fits q
  | .text s => IsText s
  | .date d written => (d.placed written 0).Valid
  | .time t written => (t.placed written 0).Valid
  | _ => True

/-- The literals in a term are within the limits. -/
def Literals (t : Term) : Prop := ∀ s, Occurs t s → Allowed s

theorem literals_part {t s : Term} (h : Literals t) (hs : s ∈ t.parts) : Literals s :=
  fun u hu => h u (.part hs hu)

theorem literals_path {t : Term} {π : Path} (h : t.path = some π) : Literals t := by
  intro s hs
  obtain ⟨π', e⟩ := occurs_path h hs
  cases s <;> trivial

mutual

/-- A value within the limits, also in what it holds. The entries of an index are distinct. -/
inductive Good : Value → Prop
  | boolean {b} : Good (.boolean b)
  | number {q} : Fits q → Good (.number q)
  | ratio {q} : Fits q → Good (.ratio q)
  | text {s} : IsText s → Good (.text s)
  | date {d : Date} : d.Valid → Good (.date d)
  | time {t : Time} : t.Valid → Good (.time t)
  | measure {q X W} : Fits q → (∀ x ∈ W, GoodThunk x.2) → Good (.measure q X W)
  | range {a b} : Good a → Good b → InOrder (.range a b) → Good (.range a b)
  | instance {i} : GoodInstance i → Good (.instance i)
  | index {es : List (Instance × List Part)} : (∀ e ∈ es, GoodInstance e.1) →
      (∀ e ∈ es, ∀ part ∈ e.2, part.Within) → Distinct es → Good (.index es)
  | list {ls} : (∀ ℓ ∈ ls, GoodThunk ℓ) → Good (.list ls)

/-- A thunk of what is within the limits. -/
inductive GoodThunk : Thunk → Prop
  | ready {v} : Good v → GoodThunk (.ready v)
  | term {Φ t} : GoodFrame Φ → Literals t → GoodThunk (.term Φ t)

/-- An instance of what is within the limits. -/
inductive GoodInstance : Instance → Prop
  | root {f} : GoodInstance (.root f)
  | applied {Φ f n arguments providers} : GoodFrame Φ →
      Literals (.apply f n arguments providers) → GoodInstance (.applied Φ f n arguments providers)
  | row {i l j d} : GoodInstance i → GoodInstance (.row i l j d)

/-- A frame of what is within the limits. -/
inductive GoodFrame : Frame → Prop
  | root : GoodFrame .root
  | mk {i ρ} : GoodInstance i → (∀ ℓ ∈ ρ, GoodThunk ℓ) → GoodFrame (.mk i ρ)
  | provider {i ρ} : GoodInstance i → (∀ ℓ ∈ ρ, GoodThunk ℓ) → GoodFrame (.provider i ρ)

end

/-- If an outcome is a value, it is within the limits. -/
def GoodOutcome (o : Outcome) : Prop := ∀ v, o = .value v → Good v

theorem good_veto {m : Cause} : GoodOutcome (.veto m) := fun _ e => by cases e

theorem good_waits {N : Waits} : GoodOutcome (.waits N) := fun _ e => by cases e

theorem good_without {o : Outcome} (h : o.NoValue) : GoodOutcome o := fun v e => absurd e (h v)

theorem good_within : ∀ {v : Value}, Good v → v.Within
  | .boolean _, _ => .boolean
  | .number _, h => by cases h; exact .number (by assumption)
  | .ratio _, h => by cases h; exact .ratio (by assumption)
  | .text _, h => by cases h; exact .text (by assumption)
  | .date _, h => by cases h; exact .date (by assumption)
  | .time _, h => by cases h; exact .time (by assumption)
  | .measure _ _ _, h => by cases h; exact .measure (by assumption)
  | .instance _, _ => .instance
  | .list _, _ => .list
  | .index _, h => by cases h; exact .index (by assumption)
  | .range a b, h => by
    cases h with
    | range ha hb ho =>
      obtain ⟨o, ho, hg⟩ := ho
      exact .range (good_within ha) (good_within hb) ho hg

theorem good_base {v : Value} (h : Good v) : Good (base v) := by
  cases h with
  | measure hq _ => exact .number hq
  | boolean => exact .boolean
  | number h => exact .number h
  | ratio h => exact .ratio h
  | text h => exact .text h
  | date h => exact .date h
  | time h => exact .time h
  | range h h' ho => exact .range h h' ho
  | «instance» h => exact .instance h
  | index h h' hd => exact .index h h' hd
  | list h => exact .list h

theorem fits_cast {n : Int} (h : n.natAbs < 2 ^ bits) : Fits (n : ℚ) := by
  refine ⟨by rwa [Rat.num_intCast], ?_⟩
  rw [Rat.den_intCast]
  exact Nat.one_lt_two_pow (by simp [bits])

theorem small {n : Nat} (h : n < 2 ^ 70) : n < 2 ^ bits :=
  h.trans_le (Nat.pow_le_pow_right (by norm_num) (by simp [bits]))

/-- A number of microseconds, in seconds. -/
theorem fits_seconds {n : Int} (h : n.natAbs < 2 ^ 70) : Fits ((n : ℚ) / 1000000) := by
  have e : (n : ℚ) / 1000000 = Rat.divInt n 1000000 := by
    rw [Rat.divInt_eq_div]
    norm_num
  rw [e]
  refine ⟨small ?_, small ?_⟩
  · have hd : (Rat.divInt n 1000000).num ∣ n := Rat.num_dvd n (by norm_num)
    by_cases h0 : n = 0
    · subst h0
      simp
    · exact (Nat.le_of_dvd (Int.natAbs_pos.mpr h0) (Int.natAbs_dvd_natAbs.mpr hd)).trans_lt h
  · have hd : ((Rat.divInt n 1000000).den : Int) ∣ 1000000 := Rat.den_dvd n 1000000
    have : (Rat.divInt n 1000000).den ∣ 1000000 := by exact_mod_cast hd
    exact (Nat.le_of_dvd (by norm_num) this).trans_lt (by norm_num)

theorem fits_neg {q : ℚ} (h : Fits q) : Fits (-q) := by
  refine ⟨?_, ?_⟩
  · rw [Rat.neg_num, Int.natAbs_neg]
    exact h.1
  · rw [Rat.neg_den]
    exact h.2

theorem fits_abs {q : ℚ} (h : Fits q) : Fits |q| := by
  rcases abs_choice q with e | e <;> rw [e]
  · exact h
  · exact fits_neg h

/-! ### Dates -/

theorem years (n : Nat) :
    ∑ y ∈ Finset.Ico 1 (n + 1), yearLength y + n / 100 = 365 * n + n / 4 + n / 400 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Ico_succ_top (by omega)]
    have hy : yearLength (n + 1) + (n + 1) / 100 + n / 4 + n / 400
        = 365 + n / 100 + (n + 1) / 4 + (n + 1) / 400 := by
      have h1 : 400 ∣ n + 1 → 100 ∣ n + 1 := (show 100 ∣ 400 by norm_num).trans
      have h2 : 100 ∣ n + 1 → 4 ∣ n + 1 := (show 4 ∣ 100 by norm_num).trans
      rw [Nat.succ_div, Nat.succ_div, Nat.succ_div]
      unfold yearLength IsLeap
      generalize n / 4 = a, n / 100 = b, n / 400 = c
      by_cases h4 : 4 ∣ n + 1 <;> by_cases h100 : 100 ∣ n + 1 <;> by_cases h400 : 400 ∣ n + 1 <;>
        simp_all <;> omega
    generalize ∑ y ∈ Finset.Ico 1 (n + 1), yearLength y = s at ih ⊢
    generalize yearLength (n + 1) = l at hy ⊢
    generalize n / 4 = a, n / 100 = b, n / 400 = c at ih hy
    generalize (n + 1) / 4 = a', (n + 1) / 100 = b', (n + 1) / 400 = c' at hy ⊢
    omega

theorem months (y m : Nat) (hm : m ≤ 12) :
    ∑ i ∈ Finset.Ico 1 m, monthLength y i + monthLength y m ≤ yearLength y ∨ m = 0 := by
  rcases Nat.eq_zero_or_pos m with h | h
  · exact .inr h
  · left
    rw [← Finset.sum_Ico_succ_top h]
    refine (Finset.sum_le_sum_of_subset
      (Finset.Ico_subset_Ico_right (show m + 1 ≤ 13 by omega))).trans ?_
    by_cases hl : IsLeap y <;> simp [Finset.sum_Ico_succ_top, monthLength, yearLength, hl]

theorem number_lt {c : Civil} (h : c.Valid) : (c.number : Int) < days := by
  obtain ⟨⟨hy, hy'⟩, ⟨hm, hm'⟩, ⟨hd, hd'⟩⟩ := h
  have h1 := (months c.year c.month hm').resolve_right (by omega)
  have h2 := years c.year
  rw [Finset.sum_Ico_succ_top hy] at h2
  unfold Civil.number days
  omega

theorem on_valid {d : Date} {c : Civil} (hd : d.Valid) (hc : c.Valid) : (d.on c).Valid := by
  have hn := number_lt hc
  obtain ⟨-, -, ho, ho'⟩ := hd
  cases d with
  | day n o =>
    refine ⟨?_, ?_, ho, ho'⟩ <;> simp only [Date.on, Date.wall, dayMicros] <;> omega
  | «instant» m o =>
    refine ⟨?_, ?_, ho, ho'⟩ <;> simp only [Date.on, Date.wall, dayMicros] <;>
      (have := Int.emod_nonneg m (show (86400000000 : Int) ≠ 0 by norm_num)
       have := Int.emod_lt_of_pos m (show (0 : Int) < 86400000000 by norm_num)
       omega)

theorem time_valid {d : Date} (hd : d.Valid) : d.time.Valid := by
  obtain ⟨-, -, ho, ho'⟩ := hd
  refine ⟨?_, ?_, ho, ho'⟩ <;> simp only [Date.time, Date.timeOf, dayMicros] <;> omega

theorem date_placed {d : Date} {written : Bool} {s : Date} (h : (d.placed written 0).Valid)
    (hs : s.Valid) : (d.placed written s.offset).Valid := by
  cases written with
  | true => exact h
  | false =>
    obtain ⟨h1, h2, -, -⟩ := h
    obtain ⟨-, -, h3, h4⟩ := hs
    cases d <;> exact ⟨h1, h2, h3, h4⟩

theorem time_placed {t : Time} {written : Bool} {s : Date} (h : (t.placed written 0).Valid)
    (hs : s.Valid) : (t.placed written s.offset).Valid := by
  cases written with
  | true => exact h
  | false =>
    obtain ⟨h1, h2, -, -⟩ := h
    obtain ⟨-, -, h3, h4⟩ := hs
    exact ⟨h1, h2, h3, h4⟩

theorem span_fits {a b : Date} (ha : a.Valid) (hb : b.Valid) : Fits (spanDuration a b) := by
  refine fits_seconds ?_
  obtain ⟨h1, h2, h3, h4⟩ := ha
  obtain ⟨h5, h6, h7, h8⟩ := hb
  unfold days dayMicros at h2 h6
  unfold Date.point
  omega

theorem span_time_fits {a b : Time} (ha : a.Valid) (hb : b.Valid) : Fits (spanTime a b) := by
  refine fits_seconds ?_
  obtain ⟨h1, h2, h3, h4⟩ := ha
  obtain ⟨h5, h6, h7, h8⟩ := hb
  unfold dayMicros at h2 h6
  unfold Time.point
  omega

theorem moved_bounds {d s : Date} {n : Int} (h : Moved d n s) : n.natAbs < 2 ^ 70 := by
  obtain ⟨⟨⟨hy, hy'⟩, -, -⟩, -⟩ := h
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, -⟩ := civil_valid d
  simp only [Civil.plusMonths] at hy hy'
  omega

theorem months_fit {a b : Date} {q : ℚ} (h : spanCalendar a b = some q) : Fits q := by
  unfold spanCalendar at h
  split at h
  · rename_i he
    cases h
    obtain ⟨⟨s, hs, -⟩, -⟩ := he.choose_spec
    exact fits_cast (small (moved_bounds hs))
  · cases h

/-! ### Operators -/

theorem exact_good {k : Amount} {q : ℚ} {v : Value} (h : exact k q = .value v) : Good v := by
  unfold exact at h
  split at h
  · rename_i hq
    cases h
    cases k
    · exact .number hq
    · exact .ratio hq
  · cases h

theorem divided_good {k : Amount} {q d : ℚ} {v : Value}
    (h : divided k q d = .value v) : Good v := by
  unfold divided at h
  split at h
  · cases h
  · exact exact_good h

theorem stepped_good {k : Amount} {f : ℚ → Int} {q d : ℚ} {v : Value}
    (h : stepped k f q d = .value v) : Good v := by
  unfold stepped at h
  split at h
  · exact exact_good h
  · cases h

theorem boolean_good {v : Value} (h : ∃ b, v = .boolean b) : Good v := by
  obtain ⟨b, rfl⟩ := h
  exact .boolean

theorem approximate_good {δ : Precision} {k : Amount} {op : Operator} {x y : ℚ} {v : Value}
    (h : approximate δ k op x y = .value v) : Good v := by
  unfold approximate at h
  split_ifs at h <;> exact exact_good h

theorem dated_good {d : Date} {v : Value} (h : dated d = .value v) : Good v := by
  unfold dated at h
  split at h
  · rename_i hd
    cases h
    exact .date hd
  · cases h

theorem datedRange_good {a b : Date} {v : Value} (h : datedRange a b = .value v) (hv : InOrder v) :
    Good v := by
  unfold datedRange at h
  split at h
  · rename_i hd
    cases h
    exact .range (.date hd.1) (.date hd.2) hv
  · cases h

theorem ranged_good {a b v : Value} (ha : Good a) (hb : Good b) (h : ranged a b = .value v) :
    Good v := by
  have ho := ranged_inOrder h
  unfold ranged at h
  split at h <;> cases h
  · exact .range hb ha ho
  · exact .range ha hb ho

theorem good_number {q : ℚ} (h : Good (.number q)) : Fits q := by cases h; assumption

theorem good_ratio {q : ℚ} (h : Good (.ratio q)) : Fits q := by cases h; assumption

theorem good_text {s : List Nat} (h : Good (.text s)) : IsText s := by cases h; assumption

theorem good_date {d : Date} (h : Good (.date d)) : d.Valid := by cases h; assumption

theorem good_time {t : Time} (h : Good (.time t)) : t.Valid := by cases h; assumption

theorem good_instance {i : Instance} (h : Good (.instance i)) : GoodInstance i := by
  cases h; assumption

theorem good_list {ls : List Thunk} (h : Good (.list ls)) : ∀ ℓ ∈ ls, GoodThunk ℓ := by
  cases h; assumption

theorem good_ends {a b : Value} (h : Good (.range a b)) : Good a ∧ Good b := by
  cases h with | range ha hb _ => exact ⟨ha, hb⟩

theorem dates_good {op : Operator} {vs : List Value} {v : Value} (hvs : ∀ u ∈ vs, Good u)
    (h : applyDates op vs = some (.value v)) : Good v := by
  unfold applyDates at h
  split at h
  case h_1 =>
    cases h
    have := (good_text (hvs _ (List.mem_singleton_self _))).2
    exact .number this
  case h_2 => exact boolean_good (holds_boolean (Option.some.inj h))
  case h_3 => cases h; exact .time (time_valid (good_date (hvs _ (List.mem_singleton_self _))))
  case h_4 =>
    have h := Option.some.inj h
    exact datedRange_good h (calendarYear_inOrder h)
  case h_5 =>
    have h := Option.some.inj h
    exact datedRange_good h (calendarMonth_inOrder h)
  case h_6 =>
    have h := Option.some.inj h
    exact datedRange_good h (calendarWeek_inOrder h)
  case h_7 =>
    have h := Option.some.inj h
    unfold shiftDuration at h
    split at h
    · exact dated_good h
    · cases h
  case h_8 =>
    have h := Option.some.inj h
    unfold shiftCalendar at h
    split at h
    · split at h
      · rename_i hc
        cases h
        exact .date (on_valid (good_date (hvs _ List.mem_cons_self)) hc)
      · cases h
    · cases h
  case h_9 =>
    cases h
    obtain ⟨ha, hb⟩ := good_ends (hvs _ (List.mem_singleton_self _))
    exact .number (span_fits (good_date ha) (good_date hb))
  case h_10 =>
    cases h
    obtain ⟨ha, hb⟩ := good_ends (hvs _ (List.mem_singleton_self _))
    exact .number (span_time_fits (good_time ha) (good_time hb))
  case h_11 =>
    obtain ⟨q, hq, e⟩ := Option.map_eq_some_iff.mp h
    cases e
    exact .number (months_fit hq)
  case h_12 =>
    cases h
    exact (good_ends (hvs _ (List.mem_singleton_self _))).1
  case h_13 =>
    cases h
    exact (good_ends (hvs _ (List.mem_singleton_self _))).2
  case h_14 => exact boolean_good (holds_boolean (Option.some.inj h))
  case h_15 =>
    exact ranged_good (hvs _ (by simp)) (hvs _ (by simp)) (Option.some.inj h)
  case h_16 =>
    have h := Option.some.inj h
    split at h
    · exact boolean_good (holds_boolean h)
    · cases h
  case h_17 => exact boolean_good (ordered_boolean h)
  case h_18 => exact boolean_good (ordered_boolean h)
  case h_19 => cases h

theorem arithmetic_good {k : Amount} {op : Operator} {a b : ℚ} {v : Value}
    (h : arithmetic k op a b = some (.value v)) : Good v := by
  unfold arithmetic at h
  split at h <;> first
    | exact exact_good (Option.some.inj h)
    | exact divided_good (Option.some.inj h)
    | exact stepped_good (Option.some.inj h)
    | exact boolean_good (holds_boolean (Option.some.inj h))
    | cases h

theorem single_good {k : Amount} {op : Operator} {a : ℚ} {v : Value} (ha : Fits a)
    (h : single k op a = some (.value v)) : Good v := by
  unfold single at h
  split at h
  · cases h
    cases k
    · exact .number (fits_abs ha)
    · exact .ratio (fits_abs ha)
  all_goals first | exact stepped_good (Option.some.inj h) | cases h

theorem plain_good {op : Operator} {vs : List Value} {v : Value} (hvs : ∀ u ∈ vs, Good u)
    (h : applyPlain op vs = some (.value v)) : Good v := by
  unfold applyPlain at h
  split at h <;> first
    | exact exact_good (Option.some.inj h)
    | exact divided_good (Option.some.inj h)
    | exact boolean_good (holds_boolean (Option.some.inj h))
    | exact arithmetic_good h
    | exact single_good (good_number (hvs _ (List.mem_singleton_self _))) h
    | exact single_good (good_ratio (hvs _ (List.mem_singleton_self _))) h
    | (cases h; exact .number (good_ratio (hvs _ (List.mem_singleton_self _))))
    | (cases h; exact .ratio (good_number (hvs _ (List.mem_singleton_self _))))
    | (cases h; exact .boolean)
    | (cases h
       refine .list fun ℓ hℓ => ?_
       rcases List.mem_append.mp hℓ with hℓ | hℓ
       · exact good_list (hvs _ (by simp)) ℓ hℓ
       · exact good_list (hvs _ (by simp)) ℓ hℓ)
    | (obtain ⟨ls', rfl, -, hm⟩ := first_sub (Option.some.inj h)
       exact .list fun ℓ hℓ => good_list (hvs _ List.mem_cons_self) ℓ (hm ℓ hℓ))
    | cases h

theorem scalar_within {v : Value} {x : Scalar} (hv : Good v) (hx : scalar v = some x) :
    x.Within := by
  cases hv with
  | boolean => cases hx; trivial
  | number h => cases hx; exact h
  | ratio h => cases hx; exact h
  | text h => cases hx; exact h
  | date h => cases hx; exact h
  | time h => cases hx; exact h
  | measure h _ => cases hx; exact h
  | range => cases hx
  | «instance» => cases hx
  | index => cases hx
  | list => cases hx

theorem part_within {v : Value} {q : Part} (hv : Good v) (hq : Meaning.part v = some q)
    (he : ¬ q.Empty) : q.Within := by
  unfold Meaning.part at hq
  split at hq
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hq
    obtain ⟨x, hx, y, hy, rfl⟩ := hq
    cases hv with
    | range ha hb ho =>
      obtain ⟨o, ho, hg⟩ := ho
      have hs := scalar_order hx hy ho
      refine ⟨scalar_within ha hx, scalar_within hb hy, ?_⟩
      cases o with
      | lt => exact hs
      | eq => exact absurd hs he
      | gt => exact absurd rfl hg
  · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hq
    exact scalar_within hv hx

theorem key_within : ∀ {vs : List Value} {key : List Part}, (∀ u ∈ vs, Good u) →
    vs.mapM part = some key → (¬ ∃ q ∈ key, q.Empty) → ∀ q ∈ key, q.Within
  | [], key, _, h, _ => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    simp [← h]
  | u :: vs, key, hv, h, he => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨q, hq, qs, hqs, rfl⟩ := h
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact part_within (hv u List.mem_cons_self) hq fun h => he ⟨_, List.mem_cons_self, h⟩
    · exact key_within (fun w hw => hv w (List.mem_cons_of_mem _ hw)) hqs
        (fun ⟨x, hx, hx'⟩ => he ⟨x, List.mem_cons_of_mem _ hx, hx'⟩) r hr

theorem index_good {op : Operator} {vs : List Value} {v : Value} (hvs : ∀ u ∈ vs, Good u)
    (h : applyIndex op vs = some (.value v)) : Good v := by
  unfold applyIndex at h
  split at h
  · obtain ⟨key, hk, ho⟩ := Option.map_eq_some_iff.mp h
    unfold entryOut at ho
    split at ho
    · cases ho
    · rename_i he
      cases ho
      have hi := good_instance (hvs _ List.mem_cons_self)
      have hw := key_within (fun u hu => hvs u (List.mem_cons_of_mem _ hu)) hk he
      refine .index (by simpa using hi) (fun e hm => ?_) (List.pairwise_singleton _ _)
      rw [List.mem_singleton.mp hm]
      exact hw
  · obtain ⟨key, -, ho⟩ := Option.map_eq_some_iff.mp h
    unfold lookupOut at ho
    split at ho
    · split at ho
      · rename_i e he
        cases ho
        have hm := List.mem_of_find?_eq_some he
        cases hvs _ List.mem_cons_self with
        | index hi _ _ => exact .instance (hi e hm)
      · cases ho
    · cases ho
  · cases h

/-- A primitive of values within the limits has one. -/
theorem apply_good {δ : Precision} {op : Operator} {vs : List Value} {v : Value}
    (hvs : ∀ u ∈ vs, Good u) (h : apply δ op vs = some (.value v)) : Good v := by
  unfold apply at h
  rcases Option.or_eq_some_iff.mp h with h | ⟨-, h⟩
  · rcases Option.or_eq_some_iff.mp h with h | ⟨-, h⟩
    · unfold applyApproximate at h
      split at h <;> first | exact approximate_good (Option.some.inj h) | cases h
    · rcases Option.or_eq_some_iff.mp h with h | ⟨-, h⟩
      · exact dates_good hvs h
      · exact plain_good hvs h
  · exact index_good hvs h

theorem bases_good {vs : List Value} (hvs : ∀ u ∈ vs, Good u) : ∀ u ∈ vs.map base, Good u := by
  intro u hu
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hu
  exact good_base (hvs w hw)

theorem applied_good {δ : Precision} {op : Operator} {vs : List Value} {v : Value}
    (hvs : ∀ u ∈ vs, Good u) (h : applied δ op vs = some (.value v)) : Good v := by
  unfold applied at h
  split at h
  · exact apply_good hvs h
  · exact apply_good hvs h
  · exact apply_good (bases_good hvs) h

theorem fold_good {δ : Precision} {op : Operator} {vs : List Value} {a v : Value} (ha : Good a)
    (hvs : ∀ u ∈ vs, Good u) (h : fold δ op a vs = some (.value v)) : Good v := by
  refine fold_all (p := Good) (fun a u b ha hu hb => apply_good (fun w hw => ?_) hb) ha hvs h
  rcases List.mem_cons.mp hw with rfl | hw
  · exact ha
  · rw [List.mem_singleton.mp hw]
    exact hu

theorem amount_good {k : Amount} {n : Int} (hn : n.natAbs < 2 ^ 70) : Good (amount k n) := by
  cases k
  · exact .number (fits_cast (small hn))
  · exact .ratio (fits_cast (small hn))

theorem entries_good {vs : List Value} (hvs : ∀ u ∈ vs, Good u) : ∀ e ∈ vs.flatMap entries,
    GoodInstance e.1 ∧ ∀ part ∈ e.2, part.Within := by
  intro e he
  obtain ⟨u, hu, he⟩ := List.mem_flatMap.mp he
  cases hvs u hu with
  | index hi hp _ => exact ⟨hi e he, hp e he⟩
  | boolean => cases he
  | number => cases he
  | ratio => cases he
  | text => cases he
  | date => cases he
  | time => cases he
  | measure => cases he
  | range => cases he
  | «instance» => cases he
  | list => cases he

theorem collect_good {δ : Precision} {op : ListOperator} {ls : List Thunk} {vs : List Value}
    {v : Value} (hl : ∀ ℓ ∈ ls, GoodThunk ℓ) (hvs : ∀ u ∈ vs, Good u)
    (h : collect δ op ls vs = some (.value v)) : Good v := by
  unfold collect at h
  split at h
  · cases h
    exact .list fun ℓ hℓ => hl ℓ ((kept_sub vs ls).2 ℓ hℓ)
  · obtain ⟨ls', rfl, -, hm⟩ := sorted_sub (Option.some.inj h)
    exact .list fun ℓ hℓ => hl ℓ (hm ℓ hℓ)
  · rename_i k
    have := amount_good (k := k) (n := 0) (by norm_num)
    exact fold_good (by exact_mod_cast this) hvs h
  · have h := Option.some.inj h
    unfold uniqueOut at h
    split at h
    · unfold holds at h
      cases h
      exact .boolean
    · cases h
  · have h := Option.some.inj h
    unfold indexOut at h
    split at h
    · split at h
      · rename_i hd
        cases h
        exact .index (fun e he => (entries_good hvs e he).1)
          (fun e he => (entries_good hvs e he).2) hd
      · cases h
    · cases h
  · rename_i k
    split at h
    · cases h
    · have := amount_good (k := k) (n := 1) (by norm_num)
      exact fold_good (by exact_mod_cast this) hvs h
  · cases h

end MeaningTypes

open MeaningTypes in
/-- In a typed frame, the binding of an implicit parameter is a typed term of its type. One that is
fixed has none but the root binding (5.1). -/
theorem bindings_typed {P : Program} {S : Signature} {σ : Request} : BindingsTyped P S σ := by
  intro hP Φ Γ g hf
  have bound := bindings hP (frame_strict hf) g
  refine ⟨bound.1, fun Φ' t e => ?_⟩
  obtain ⟨τ, Γ', outside, ht⟩ := bound.2 _ _ e
  have whole : FrameTyped P S σ Φ' Γ' := by
    cases ht.frame with
    | root => exact .root
    | mk _ _ _ _ typed => exact typed rfl outside
    | provider _ _ _ _ typed => exact typed rfl outside
  exact ⟨Γ', whole, ht.typed, ht.native⟩

end Lemma.Meaning
