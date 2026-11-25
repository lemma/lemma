import Proofs.Derivations
import Proofs.Meaning
import Specification.Types

/-! What the soundness of the types (`CORE.md` 4, 6 and 12, theorem 1) rests on: types in other frames,
the bindings of implicit parameters, operators on typed values, and the limits of values. -/

namespace Lemma.Meaning

namespace MeaningTypes

variable {P : Program} {S : Signature} {σ : Request}

/-! ## Paths in frames -/

theorem denotes_labels {Φ' Φ : Frame} : ∀ {labels : List Nat} {s t : Term},
    (∀ i, Evaluates P σ Φ' s (.value (.instance i)) → Evaluates P σ Φ t (.value (.instance i))) →
    ∀ i, Evaluates P σ Φ' (labels.foldl .project s) (.value (.instance i)) →
      Evaluates P σ Φ (labels.foldl .project t) (.value (.instance i))
  | [], _, _, h, i, he => h i he
  | label :: labels, s, t, h, i, he => by
    refine denotes_labels (labels := labels) (s := .project s label) (t := .project t label) ?_ i he
    intro j hj
    cases hj with
    | project he hD ht ho => exact .project (h _ he) hD ht ho
    | noInstance _ hn => exact absurd rfl (hn _)

theorem denotes_root {Φ' Φ : Frame} {π : Path} (h : ∀ i,
    Evaluates P σ Φ' π.root.term (.value (.instance i)) →
      Evaluates P σ Φ π.root.term (.value (.instance i))) {i : Instance}
    (hd : Denotes P σ Φ' π i) : Denotes P σ Φ π i :=
  denotes_labels h i hd

/-- A path denotes the same in a frame of the same instance that has its variable. -/
theorem denotes_like {Φ' Φ : Frame} {π : Path} (hi : Φ'.inst = Φ.inst)
    (hb : ∀ k, π.root = .binder k → ∀ ℓ, Φ'.bound[k]? = some ℓ → Φ.bound[k]? = some ℓ)
    {i : Instance} (hd : Denotes P σ Φ' π i) : Denotes P σ Φ π i := by
  refine denotes_root (fun j hj => ?_) hd
  cases hr : π.root with
  | self =>
    rw [hr] at hj
    cases hj with | self h => exact .self (hi ▸ h)
  | parameter x =>
    rw [hr] at hj
    cases hj with | parameter h hD hp hg hf => exact .parameter (hi ▸ h) hD hp hg hf
  | result r =>
    rw [hr] at hj
    cases hj with | result h hD hp hg => exact .result (hi ▸ h) hD hp hg
  | binder k =>
    rw [hr] at hj
    cases hj with | binder h hf => exact .binder (hb k hr _ h) hf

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
  | .quantity _ _ _ _, _, h | .magnitude _ _ _, _, h | .keep _ _ _, _, h | .fresh _ _ _ _, _, h
  | .total _ _ _ _, _, h => by cases h

/-! ## Subsumption -/

theorem origin_fits_refl (o : Origin) : o.Fits o := by
  cases o with
  | none => exact .none
  | one => exact .one (Finset.Subset.refl _)
  | several => exact .several

theorem measure_fits_refl (m : MeasureType) : m.Fits m :=
  ⟨rfl, Finset.Subset.refl _, origin_fits_refl _⟩

theorem origin_fits_trans {a b c : Origin} (h : a.Fits b) (h' : b.Fits c) : a.Fits c := by
  cases h' with
  | none => exact h
  | several => exact .several
  | one s' => cases h with | one s => exact .one (s.trans s')

theorem measure_fits_trans {a b c : MeasureType} (h : a.Fits b) (h' : b.Fits c) : a.Fits c :=
  ⟨h.family.trans h'.family, h'.units.trans h.units, origin_fits_trans h.origin h'.origin⟩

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
    (hw : WellFormed P Γ T') : HasType P S Γ t T' := by
  cases h with | fits hr hw' hf' _ => exact .fits hr hw' (fits_trans hf' hf) hw

theorem wellFormed {Γ : Scope} {t : Term} {T : Ty} (h : HasType P S Γ t T) : WellFormed P Γ T := by
  cases h with | fits _ _ _ hw => exact hw

/-- What a well-formed type says in every scope. -/
def Grounded (P : Program) : Base → Prop
  | .inst ds => DefinitionsIn P ds
  | .index ds parts _ => DefinitionsIn P ds ∧ KeyIn P parts
  | _ => True

theorem grounded {Γ : Scope} {E : Base} (h : BaseIn P Γ E) : Grounded P E := by
  cases E with
  | inst => exact h
  | index => exact h
  | boolean => trivial
  | scalar => trivial
  | measure => trivial
  | range => trivial
  | row => trivial

/-! ## Transport -/

theorem originMoves_refl (Φ : Frame) (o : Origin) : OriginMoves P σ Φ Φ o o := by
  cases o with
  | none => exact .none
  | one => exact .one (Finset.Subset.refl _) fun _ h => h
  | several => exact .several

theorem measureMoves_refl (Φ : Frame) (m : MeasureType) : MeasureMoves P σ Φ Φ m m :=
  ⟨rfl, Finset.Subset.refl _, originMoves_refl Φ _⟩

theorem baseMoves_refl (Φ : Frame) (E : Base) : BaseMoves P σ Φ Φ E E := by
  cases E with
  | boolean => exact .boolean
  | scalar => exact .scalar
  | measure m => exact .measure (measureMoves_refl Φ m)
  | range R =>
    cases R with
    | scalar => exact .rangeScalar
    | measure m => exact .rangeMeasure (measureMoves_refl Φ m)
  | inst => exact .inst (Finset.Subset.refl _)
  | row => exact .row rfl
  | index => exact .index (Finset.Subset.refl _)

theorem moves_refl (Φ : Frame) (T : Ty) : Moves P σ Φ Φ T T := by
  cases T with
  | item => exact .item (baseMoves_refl Φ _)
  | list => exact .list (baseMoves_refl Φ _)

theorem originMoves_trans {Φ₁ Φ₂ Φ₃ : Frame} {a b c : Origin} (h : OriginMoves P σ Φ₁ Φ₂ a b)
    (h' : OriginMoves P σ Φ₂ Φ₃ b c) : OriginMoves P σ Φ₁ Φ₃ a c := by
  cases h' with
  | none => cases h with | none => exact .none
  | several => exact .several
  | one s' d' => cases h with | one s d => exact .one (s.trans s') fun i hi => d' i (d i hi)

theorem measureMoves_trans {Φ₁ Φ₂ Φ₃ : Frame} {a b c : MeasureType}
    (h : MeasureMoves P σ Φ₁ Φ₂ a b) (h' : MeasureMoves P σ Φ₂ Φ₃ b c) :
    MeasureMoves P σ Φ₁ Φ₃ a c :=
  ⟨h.family.trans h'.family, h'.units.trans h.units, originMoves_trans h.origin h'.origin⟩

theorem baseMoves_trans {Φ₁ Φ₂ Φ₃ : Frame} {a b c : Base} (h : BaseMoves P σ Φ₁ Φ₂ a b)
    (h' : BaseMoves P σ Φ₂ Φ₃ b c) : BaseMoves P σ Φ₁ Φ₃ a c := by
  cases h' with
  | boolean => cases h with | boolean => exact .boolean
  | scalar => cases h with | scalar => exact .scalar
  | measure m' => cases h with | measure m => exact .measure (measureMoves_trans m m')
  | rangeScalar => cases h with | rangeScalar => exact .rangeScalar
  | rangeMeasure m' =>
    cases h with | rangeMeasure m => exact .rangeMeasure (measureMoves_trans m m')
  | inst s' => cases h with | inst s => exact .inst (s.trans s')
  | row i' => cases h with | row i => exact .row (i.trans i')
  | index s' => cases h with | index s => exact .index (s.trans s')

theorem moves_trans {Φ₁ Φ₂ Φ₃ : Frame} {a b c : Ty} (h : Moves P σ Φ₁ Φ₂ a b)
    (h' : Moves P σ Φ₂ Φ₃ b c) : Moves P σ Φ₁ Φ₃ a c := by
  cases h' with
  | item e' => cases h with | item e => exact .item (baseMoves_trans e e')
  | list e' => cases h with | list e => exact .list (baseMoves_trans e e')

theorem originMoves_fits {Φ' Φ : Frame} {a b c : Origin} (h : OriginMoves P σ Φ' Φ a b)
    (h' : b.Fits c) : OriginMoves P σ Φ' Φ a c := by
  cases h' with
  | none => exact h
  | several => exact .several
  | one s' => cases h with | one s d => exact .one (s.trans s') d

theorem measureMoves_fits {Φ' Φ : Frame} {a b c : MeasureType} (h : MeasureMoves P σ Φ' Φ a b)
    (h' : b.Fits c) : MeasureMoves P σ Φ' Φ a c :=
  ⟨h.family.trans h'.family, h'.units.trans h.units, originMoves_fits h.origin h'.origin⟩

/-- A type is transported between frames when its path denotes the same and its row is of the same
instance. -/
theorem baseMoves_of {Φ' Φ : Frame} {E : Base} (hr : ∀ d, E = .row d → Φ'.inst = Φ.inst)
    (hp : ∀ m π ds, E.measured = some m → m.origin = .one π ds →
      ∀ i, Denotes P σ Φ' π i → Denotes P σ Φ π i) : BaseMoves P σ Φ' Φ E E := by
  have hm : ∀ m, E.measured = some m → MeasureMoves P σ Φ' Φ m m := by
    intro m e
    refine ⟨rfl, Finset.Subset.refl _, ?_⟩
    cases ho : m.origin with
    | none => exact .none
    | one π ds => exact .one (Finset.Subset.refl _) (hp m π ds e ho)
    | several => exact .several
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

theorem moves_of {Φ' Φ : Frame} {T : Ty} (h : BaseMoves P σ Φ' Φ T.base T.base) :
    Moves P σ Φ' Φ T T := by
  cases T with
  | item => exact .item h
  | list => exact .list h

theorem moves_free {Φ' Φ : Frame} {T : Ty} (h : Free T) : Moves P σ Φ' Φ T T :=
  moves_of (baseMoves_of (fun d e => absurd e (h.1 d)) fun m π ds e e' =>
    absurd e' (h.2 m π ds e))

/-- A type of the scope of a definition says the same in every frame of an instance. -/
theorem moves_inst {f : Nat} {T : Ty} {Φ' Φ : Frame} (hw : WellFormed P (.of f) T)
    (hi : Φ'.inst = Φ.inst) : Moves P σ Φ' Φ T T := by
  refine moves_of (baseMoves_of (fun _ _ => hi) fun m π ds e e' i hd => ?_)
  refine denotes_like hi (fun k hk => ?_) hd
  have hm : MeasureIn P (.of f) m := by
    unfold WellFormed at hw
    cases hb : T.base with
    | measure m' => rw [hb] at hw e; cases e; exact hw
    | range R =>
      rw [hb] at hw e
      cases R with
      | scalar => cases e
      | measure m' => cases e; exact hw
    | boolean => rw [hb] at e; cases e
    | scalar => rw [hb] at e; cases e
    | inst => rw [hb] at e; cases e
    | row => rw [hb] at e; cases e
    | index => rw [hb] at e; cases e
  have := hm.origin
  rw [e'] at this
  have hr := this.1
  rw [hk] at hr
  exact absurd hr (by simp [RootIn, Scope.of])

/-! ## Values, thunks -/

theorem declares_mono {F : Nat} {units units' : Finset Nat} {f : Nat} (h : Declares P F units f)
    (hs : units' ⊆ units) : Declares P F units' f := ⟨h.1, fun u hu => h.2 u (hs hu)⟩

theorem ownedBy_moves {Φ' Φ : Frame} {a b : Origin} {w : Option Instance}
    (h : OwnedBy P σ Φ' a w) (hm : OriginMoves P σ Φ' Φ a b) : OwnedBy P σ Φ b w := by
  cases hm with
  | none => exact h
  | several => trivial
  | one s d =>
    obtain ⟨i, rfl, hi, hd⟩ := h
    exact ⟨i, rfl, s hi, d i hd⟩

theorem measure_typed_moves {Φ' Φ : Frame} {v : Value} {a b : MeasureType}
    (h : ItemTyped P S σ Φ' v (.measure a)) (hm : MeasureMoves P σ Φ' Φ a b) :
    ItemTyped P S σ Φ v (.measure b) := by
  cases h with
  | @measure _ q _ w hi hd ho =>
    have e := hm.family
    rw [e] at hd ⊢
    exact .measure hi (fun i hw => declares_mono (hd i hw) hm.units) (ownedBy_moves ho hm.origin)

theorem item_moves {Φ' Φ : Frame} {v : Value} {E E' : Base} (h : ItemTyped P S σ Φ' v E)
    (hm : BaseMoves P σ Φ' Φ E E') : ItemTyped P S σ Φ v E' := by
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

theorem item_fits {Φ : Frame} {v : Value} {E E' : Base} (h : ItemTyped P S σ Φ v E)
    (hf : E.Fits E') : ItemTyped P S σ Φ v E' := by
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
    (h : ThunkTyped P S σ Φ' ℓ (.item E)) (hm : BaseMoves P σ Φ' Φ E E') :
    ThunkTyped P S σ Φ ℓ (.item E') := by
  cases h with
  | ready hv => cases hv with | item hv => exact .ready (.item (item_moves hv hm))
  | term hf ht hn hm' => exact .term hf ht hn (moves_trans hm' (.item hm))
  | veto hf => exact .veto hf

theorem thunk_item_fits {Φ : Frame} {ℓ : Thunk} {E E' : Base}
    (h : ThunkTyped P S σ Φ ℓ (.item E)) (hf : E.Fits E') (hg : Grounded P E') :
    ThunkTyped P S σ Φ ℓ (.item E') := by
  cases h with
  | ready hv => cases hv with | item hv => exact .ready (.item (item_fits hv hf))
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

theorem value_moves {Φ' Φ : Frame} {v : Value} {T T' : Ty} (h : ValueTyped P S σ Φ' v T)
    (hm : Moves P σ Φ' Φ T T') : ValueTyped P S σ Φ v T' := by
  cases hm with
  | item hm => cases h with | item h => exact .item (item_moves h hm)
  | list hm =>
    cases h with
    | list hl ht => exact .list hl fun ℓ hℓ => thunk_item_moves (ht ℓ hℓ) hm

theorem value_fits {Φ : Frame} {v : Value} {T T' : Ty} (h : ValueTyped P S σ Φ v T)
    (hf : T.Fits T') (hg : Grounded P T'.base) : ValueTyped P S σ Φ v T' := by
  cases hf with
  | item hf => cases h with | item h => exact .item (item_fits h hf)
  | list hf hn =>
    cases h with
    | list hl ht => exact .list (hl.trans hn) fun ℓ hℓ => thunk_item_fits (ht ℓ hℓ) hf hg

theorem thunk_moves {Φ' Φ : Frame} {ℓ : Thunk} {T T' : Ty} (h : ThunkTyped P S σ Φ' ℓ T)
    (hm : Moves P σ Φ' Φ T T') : ThunkTyped P S σ Φ ℓ T' := by
  cases h with
  | ready hv => exact .ready (value_moves hv hm)
  | term hf ht hn hm' => exact .term hf ht hn (moves_trans hm' hm)
  | veto hf => exact .veto hf

/-! ## Frames -/

theorem frame_inst {Φ : Frame} {Γ : Scope} {f : Nat} (h : FrameTyped P S σ Φ Γ)
    (hd : Γ.definition = some f) :
    ∃ i, Φ.inst = some i ∧ InstanceTyped P S σ i ∧ i.definition = f := by
  cases h with
  | root => cases hd
  | mk hi he _ _ => exact ⟨_, rfl, hi, Option.some.inj (he.symm.trans hd)⟩
  | provider hi he _ _ => exact ⟨_, rfl, hi, Option.some.inj (he.symm.trans hd)⟩

theorem frame_inst' {Φ : Frame} {Γ : Scope} {i : Instance} (h : FrameTyped P S σ Φ Γ)
    (hi : Φ.inst = some i) : InstanceTyped P S σ i ∧ Γ.definition = some i.definition := by
  cases h with
  | root => cases hi
  | mk ht he _ _ => cases hi; exact ⟨ht, he⟩
  | provider ht he _ _ => cases hi; exact ⟨ht, he⟩

theorem frame_at {Φ : Frame} {Γ : Scope} (h : FrameTyped P S σ Φ Γ) (L : Level) :
    FrameTyped P S σ Φ (Γ.at L) := by
  cases h with
  | root => exact .root
  | mk hi hd hl hb => exact .mk hi hd hl hb
  | provider hi hd hl hb => exact .provider hi hd hl hb

theorem frame_of {i : Instance} {Γ : Scope} (hi : InstanceTyped P S σ i)
    (hd : Γ.definition = some i.definition) (hb : Γ.binders = []) :
    FrameTyped P S σ i.frame Γ :=
  .mk hi hd (by rw [hb]; rfl) fun k ℓ T h => by simp at h

theorem frame_provider {i : Instance} {Γ : Scope} (hi : InstanceTyped P S σ i)
    (hd : Γ.definition = some i.definition) (hb : Γ.binders = []) :
    FrameTyped P S σ (.provider i []) Γ :=
  .provider hi hd (by rw [hb]; rfl) fun k ℓ T h => by simp at h

theorem frame_bound {Φ : Frame} {Γ : Scope} (h : FrameTyped P S σ Φ Γ) :
    Φ.bound.length = Γ.binders.length := by
  cases h with
  | root => rfl
  | mk _ _ hl _ => exact hl
  | provider _ _ hl _ => exact hl

theorem frame_binder {Φ : Frame} {Γ : Scope} (h : FrameTyped P S σ Φ Γ) {k : Nat} {ℓ : Thunk} {T : Ty}
    (hk : Φ.bound[k]? = some ℓ) (hT : Γ.binders[k]? = some T) : ThunkTyped P S σ Φ ℓ T := by
  cases h with
  | root => cases hT
  | mk _ _ _ hb => exact hb k ℓ T hk hT
  | provider _ _ _ hb => exact hb k ℓ T hk hT

theorem extend_inst (Φ : Frame) (ℓ : Thunk) : (Φ.extend ℓ).inst = Φ.inst := by
  cases Φ <;> rfl

theorem extend_bound (Φ : Frame) (ℓ : Thunk) {k : Nat} {ℓ' : Thunk} (h : Φ.bound[k]? = some ℓ') :
    (Φ.extend ℓ).bound[k]? = some ℓ' := by
  cases Φ with
  | root => cases h
  | mk i ρ =>
    simp only [Frame.extend, Frame.bound] at h ⊢
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1, h]
  | provider i ρ =>
    simp only [Frame.extend, Frame.bound] at h ⊢
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1, h]

theorem extend_bound' (Φ : Frame) (ℓ : Thunk) {k : Nat} {ℓ' : Thunk} (hk : k < Φ.bound.length)
    (h : (Φ.extend ℓ).bound[k]? = some ℓ') : Φ.bound[k]? = some ℓ' := by
  cases Φ with
  | root => cases h
  | mk i ρ =>
    simp only [Frame.extend, Frame.bound] at h hk ⊢
    rwa [List.getElem?_append_left hk] at h
  | provider i ρ =>
    simp only [Frame.extend, Frame.bound] at h hk ⊢
    rwa [List.getElem?_append_left hk] at h

theorem moves_extend (Φ : Frame) (ℓ : Thunk) (T : Ty) : Moves P σ Φ (Φ.extend ℓ) T T :=
  moves_of (baseMoves_of (fun _ _ => (extend_inst Φ ℓ).symm) fun _ _ _ _ _ _ hd =>
    denotes_like (extend_inst Φ ℓ).symm (fun _ _ _ h => extend_bound Φ ℓ h) hd)

theorem extended_binders {Φ : Frame} {Γ : Scope} {ρ : List Thunk} {ℓ : Thunk} {E : Base}
    (hl : ρ.length = Γ.binders.length) (ht : ThunkTyped P S σ Φ ℓ (.item E))
    (hb : ∀ (k : Nat) ℓ T, ρ[k]? = some ℓ → Γ.binders[k]? = some T → ThunkTyped P S σ Φ ℓ T)
    (k : Nat) (ℓ' : Thunk) (T : Ty) (hk : (ρ ++ [ℓ])[k]? = some ℓ')
    (hT : (Γ.bind E).binders[k]? = some T) : ThunkTyped P S σ (Φ.extend ℓ) ℓ' T := by
  refine thunk_moves ?_ (moves_extend Φ ℓ T)
  simp only [Scope.bind] at hT
  by_cases h : k < ρ.length
  · rw [List.getElem?_append_left h] at hk
    rw [List.getElem?_append_left (hl ▸ h)] at hT
    exact hb k ℓ' T hk hT
  · have h : ρ.length ≤ k := not_lt.mp h
    rw [List.getElem?_append_right h] at hk
    rw [List.getElem?_append_right (hl ▸ h), ← hl] at hT
    obtain ⟨hn, rfl⟩ := List.getElem?_eq_some_iff.mp hk
    obtain ⟨hn', rfl⟩ := List.getElem?_eq_some_iff.mp hT
    simpa using ht

theorem frame_extend {Φ : Frame} {Γ : Scope} {ℓ : Thunk} {E : Base} (h : FrameTyped P S σ Φ Γ)
    (hd : Γ.definition ≠ none) (ht : ThunkTyped P S σ Φ ℓ (.item E)) :
    FrameTyped P S σ (Φ.extend ℓ) (Γ.bind E) := by
  cases h with
  | root => exact absurd rfl hd
  | mk hi he hl hb =>
    refine .mk hi he ?_ (extended_binders (Φ := .mk _ _) hl ht hb)
    simp [Scope.bind, hl]
  | provider hi he hl hb =>
    refine .provider hi he ?_ (extended_binders (Φ := .provider _ _) hl ht hb)
    simp [Scope.bind, hl]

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
  | .quantity _ _ _ _, _, h, _, _ | .magnitude _ _ _, _, h, _, _ | .keep _ _ _, _, h, _, _
  | .fresh _ _ _ _, _, h, _, _ | .total _ _ _ _, _, h, _, _ => by cases h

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

theorem native_quantity {Γ : Scope} {d : Option Nat} {n : ℚ} {F u : Nat} {ω : Option Term} {T : Ty}
    (h : HasType P S Γ (.quantity n F u ω) T) : Native P d (.quantity n F u ω) := by
  intro f n as bs ho
  cases h with
  | fits hr _ _ _ =>
    cases hr with
    | quantity _ _ hω _ _ =>
      cases hω with
      | nobody => cases ho with | part hs _ => cases hs
      | path hp _ =>
        cases ho with
        | part hs ho =>
          simp only [Term.parts, Option.toList_some, List.mem_singleton] at hs
          subst hs
          exact native_path hp _ _ _ _ ho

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
        | comparison hc => simp [Comparison] at hc
        | scaling hc => simp [Scaling] at hc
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
  free : ∀ x literal t, (x, literal, t) ∈ arguments → Rowless (S.parameter f x)
  pathless : ∀ x t, (x, false, t) ∈ arguments → ¬ IsVeto t → Pathless (S.parameter f x)
  argument : ∀ x t, (x, false, t) ∈ arguments → ¬ IsVeto t →
    ∃ L, HasType P S (Γ.at L) t (S.parameter f x)
  literal : ∀ x t, (x, true, t) ∈ arguments → IsLiteralArgument t ∧
    ∃ L, HasType P S (Γ.literal f L) t (S.parameter f x)
  provider : ∀ g t, (g, t) ∈ providers → ¬ S.fixed g ∧ ∃ L, HasType P S (Γ.at L) t (S.implicit g)

theorem application {Γ : Scope} {f n : Nat} {arguments : List (Nat × Bool × Term)}
    {providers : List (Nat × Term)} {T : Ty} (h : HasType P S Γ (.apply f n arguments providers) T) :
    Application P S Γ f arguments providers := by
  cases h with
  | fits hr _ _ _ =>
    cases hr with
    | apply as bs hD _ _ _ _ hx hp ha hl hl' _ hg hb _ =>
      exact ⟨⟨_, hD⟩, fun x l t m => (hx x l t m).2, hp, fun x t m hv => ⟨_, ha x t m hv⟩,
        fun x t m => ⟨hl x t m, _, hl' x t m⟩, fun g t m => ⟨(hg g t m).2, _, hb g t m⟩⟩

theorem rows_cases {T : Ty} {d : Nat} (h : RowsOf T d) :
    (∃ n, T = .list (.inst {d}) n) ∨ ∃ n, T = .list (.row d) n := by
  cases h with
  | inst => exact .inl ⟨_, rfl⟩
  | row => exact .inr ⟨_, rfl⟩

theorem definition_of (hP : ProgramTyped P S) {i : Instance} (hi : InstanceTyped P S σ i) :
    ∃ D, P.definitionOf i = some D := by
  cases hi with
  | root => exact ⟨_, List.getElem?_eq_getElem hP.root⟩
  | applied _ ht _ => exact (application ht).definition
  | @row i D x p d j hi hD hp ha hr =>
    have hw := ((hP.definitions _ D hD).parameters x p hp).wellFormed
    rcases rows_cases hr with ⟨n, e⟩ | ⟨n, e⟩
    · rw [e] at hw
      exact ⟨_, List.getElem?_eq_getElem (hw.2 d (by simp))⟩
    · rw [e] at hw
      have hd : i.definition = d := Option.some.inj hw
      subst hd
      exact ⟨D, hD⟩

theorem provider_typed (hP : ProgramTyped P S) {i : Instance} {g : Nat} {t : Term}
    (hi : InstanceTyped P S σ i) (h : P.provider i g = some t) :
    ¬ S.fixed g ∧ TermTyped P S σ (.provider i []) (.of i.definition) t (S.implicit g) := by
  simp only [Program.provider, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨D, hD, b, hb, h⟩ := h
  cases h
  have hm := List.mem_of_find?_eq_some hb
  have hg : b.1 = g := by simpa using List.find?_some hb
  subst hg
  obtain ⟨-, hf, L, -, ht⟩ := (hP.definitions _ D hD).providers b hm
  exact ⟨hf, frame_provider hi rfl rfl, ht, native_term (terms_provider hD hm)⟩

/-- A binding that an instance has is of a typed term. -/
def Bound (P : Program) (S : Signature) (σ : Request) (g : Nat) (b : Option (Frame × Term)) : Prop :=
  (S.fixed g → b = none) ∧
    ∀ Φ t, b = some (Φ, t) → ∃ Γ, TermTyped P S σ Φ Γ t (S.implicit g)

theorem bound_none {g : Nat} : Bound P S σ g none := ⟨fun _ => rfl, fun _ _ h => by cases h⟩

theorem bound_provider (hP : ProgramTyped P S) {i : Instance} {g : Nat} {t : Term}
    (hi : InstanceTyped P S σ i) (h : P.provider i g = some t) :
    Bound P S σ g (some (.provider i [], t)) := by
  obtain ⟨hf, ht⟩ := provider_typed hP hi h
  exact ⟨fun hg => absurd hg hf, fun Φ t' e => by cases e; exact ⟨_, ht⟩⟩

theorem received_typed (hP : ProgramTyped P S) (g : Nat) : ∀ i : Instance, InstanceTyped P S σ i →
    Bound P S σ g (i.received P g)
  | .root _, _ => by unfold Instance.received; exact bound_none
  | .row i l j d, h => by
    have hi : InstanceTyped P S σ i := by cases h; assumption
    unfold Instance.received
    split
    · rename_i e he
      exact bound_provider hP hi he
    · exact received_typed hP g i hi
  | .applied .root f n arguments providers, h => by
    unfold Instance.received
    cases h with
    | applied hΦ ht hn =>
      split
      · rename_i b hb
        have hm := List.mem_of_find?_eq_some hb
        have hg : b.1 = g := by simpa using List.find?_some hb
        subst hg
        obtain ⟨hf, L, ht'⟩ := (application ht).provider _ _ hm
        refine ⟨fun h => absurd h hf, fun Φ t e => ?_⟩
        cases e
        exact ⟨_, frame_at hΦ L, ht', native_part hn
          (List.mem_append_right _ (List.mem_map.mpr ⟨b, hm, rfl⟩))⟩
      · exact bound_none
  | .applied (.mk i ρ) f n arguments providers, h => by
    unfold Instance.received
    cases h with
    | applied hΦ ht hn =>
      split
      · rename_i b hb
        have hm := List.mem_of_find?_eq_some hb
        have hg : b.1 = g := by simpa using List.find?_some hb
        subst hg
        obtain ⟨hf, L, ht'⟩ := (application ht).provider _ _ hm
        refine ⟨fun h => absurd h hf, fun Φ t e => ?_⟩
        cases e
        exact ⟨_, frame_at hΦ L, ht', native_part hn
          (List.mem_append_right _ (List.mem_map.mpr ⟨b, hm, rfl⟩))⟩
      · have hi := (frame_inst' hΦ rfl).1
        simp only
        split
        · rename_i e he
          exact bound_provider hP hi he
        · exact received_typed hP g i hi
  | .applied (.provider i ρ) f n arguments providers, h => by
    unfold Instance.received
    cases h with
    | applied hΦ ht hn =>
      split
      · rename_i b hb
        have hm := List.mem_of_find?_eq_some hb
        have hg : b.1 = g := by simpa using List.find?_some hb
        subst hg
        obtain ⟨hf, L, ht'⟩ := (application ht).provider _ _ hm
        refine ⟨fun h => absurd h hf, fun Φ t e => ?_⟩
        cases e
        exact ⟨_, frame_at hΦ L, ht', native_part hn
          (List.mem_append_right _ (List.mem_map.mpr ⟨b, hm, rfl⟩))⟩
      · exact received_typed hP g i (frame_inst' hΦ rfl).1

theorem bindings (hP : ProgramTyped P S) {Φ : Frame} {Γ : Scope} (h : FrameTyped P S σ Φ Γ)
    (g : Nat) : Bound P S σ g (Φ.binding P g) := by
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
theorem instance_site : ∀ i : Instance, InstanceTyped P S σ i →
    ∃ bound, InstanceSite P S i.path i.definition bound ∧
      ∀ x, i.argument x = none → x ∉ bound := by
  have none_bound : ∀ {Φ : Frame} {f n x : Nat} {arguments : List (Nat × Bool × Term)}
      {providers : List (Nat × Term)},
      (Instance.applied Φ f n arguments providers).argument x = none →
        x ∉ arguments.map (·.1) := by
    intro Φ f n x arguments providers h hm
    simp only [Instance.argument, Option.map_eq_none_iff, List.find?_eq_none, decide_eq_true_eq] at h
    obtain ⟨a, ha, e⟩ := List.mem_map.mp hm
    exact h a ha e
  intro i
  suffices H : ∀ n (i : Instance), sizeOf i ≤ n → InstanceTyped P S σ i →
      ∃ bound, InstanceSite P S i.path i.definition bound ∧
        ∀ x, i.argument x = none → x ∉ bound from H _ i le_rfl
  intro n
  induction n with
  | zero => intro i hn; cases i <;> simp at hn
  | succ n ih =>
    intro i hn h
    cases h with
    | root => exact ⟨[], by simpa [Instance.path, Instance.definition] using .root, by simp⟩
    | @applied Φ Γ f m arguments providers hΦ ht hN =>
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
    (hi : InstanceTyped P S σ i) (hD : P.definitionOf i = some D) (hp : D.parameters[x]? = some p)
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
    (hi : InstanceTyped P S σ i) (hD : P.definitionOf i = some D) (hx : x < D.parameters.length) :
    TermTyped P S σ i.frame (.of i.definition) (.parameter x) (S.parameter i.definition x) := by
  have hw := ((hP.definitions _ D hD).parameters x _ (List.getElem?_eq_getElem hx)).wellFormed
  refine ⟨frame_of hi rfl rfl, .fits (.parameter rfl hD hx ?_) hw (fits_refl _) hw,
    native_path (π := ⟨.parameter x, []⟩) rfl⟩
  intro r hr
  cases hr

theorem result_typed (hP : ProgramTyped P S) {i : Instance} {D : Definition} {r : Nat}
    (hi : InstanceTyped P S σ i) (hD : P.definitionOf i = some D) (hr : r < D.results.length) :
    TermTyped P S σ i.frame (.of i.definition) (.result r) (S.result i.definition r) := by
  have hw := ((hP.definitions _ D hD).results r _ (List.getElem?_eq_getElem hr)).1
  refine ⟨frame_of hi rfl rfl, .fits (.result rfl hD hr ?_) hw (fits_refl _) hw,
    native_path (π := ⟨.result r, []⟩) rfl⟩
  intro r hr
  cases hr

/-- The body of a result in the scope of its definition. -/
theorem body_typed (hP : ProgramTyped P S) {i : Instance} {D : Definition} {r : Nat} {q : Result}
    (hi : InstanceTyped P S σ i) (hD : P.definitionOf i = some D) (hq : D.results[r]? = some q) :
    WellFormed P (.of i.definition) (S.result i.definition r) ∧
      TermTyped P S σ i.frame (.of i.definition) q.body (S.result i.definition r) := by
  obtain ⟨hw, ht⟩ := (hP.definitions _ D hD).results r q hq
  exact ⟨hw, frame_of hi rfl rfl, ht, native_term (terms_body hD (List.mem_of_getElem? hq))⟩

theorem field_typed (hP : ProgramTyped P S) {i : Instance} {D : Definition} {label : Nat} {t : Term}
    {T : Ty} (hi : InstanceTyped P S σ i) (hD : P.definitionOf i = some D)
    (ht : D.field label = some t) (hT : FieldType P S i.definition label T) :
    TermTyped P S σ i.frame (.of i.definition) t T := by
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
      WellFormed P (.of d) T' := by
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

theorem origin_lift (hP : ProgramTyped P S) {Φ : Frame} {i : Instance} {D : Definition}
    {e : Option Path} (hD : P.definitionOf i = some D) (he : ∀ ρ, e = some ρ → Denotes P σ Φ ρ i)
    (o : Origin) : OriginMoves P σ i.frame Φ o (o.lift D e) := by
  cases o with
  | none => exact .none
  | several => exact .several
  | one π ds =>
    unfold Origin.lift
    simp only
    split
    · rename_i ρ labels hl
      have hρ := he ρ rfl
      refine .one (Finset.Subset.refl _) fun j hj => ?_
      unfold Denotes Path.term
      simp only [List.foldl_append]
      refine denotes_labels (fun k hk => ?_) j hj
      have hn := (hP.definitions _ D hD).labels
      cases hr : π.root with
      | self =>
        rw [hr] at hk hl
        cases hl
        cases hk with | self h => cases h; exact hρ
      | parameter x =>
        rw [hr] at hk hl
        simp only [Definition.labelsTo, Option.map_eq_some_iff] at hl
        obtain ⟨p, hp, rfl⟩ := hl
        exact .project hρ hD (field_parameter hn hp) hk
      | result r =>
        rw [hr] at hk hl
        simp only [Definition.labelsTo, Option.map_eq_some_iff] at hl
        obtain ⟨q, hq, rfl⟩ := hl
        exact .project hρ hD (field_result hn hq) hk
      | binder k => rw [hr] at hl; cases hl
    · exact .several

theorem base_lift (hP : ProgramTyped P S) {Φ : Frame} {i : Instance} {D : Definition}
    {e : Option Path} (hD : P.definitionOf i = some D) (he : ∀ ρ, e = some ρ → Denotes P σ Φ ρ i)
    {E : Base} (hE : ∀ d, E ≠ .row d) : BaseMoves P σ i.frame Φ E (E.lift D e) := by
  cases E with
  | boolean => exact .boolean
  | scalar => exact .scalar
  | measure m =>
    exact .measure ⟨rfl, Finset.Subset.refl _, origin_lift hP hD he _⟩
  | range R =>
    cases R with
    | scalar => exact .rangeScalar
    | measure m => exact .rangeMeasure ⟨rfl, Finset.Subset.refl _, origin_lift hP hD he _⟩
  | inst => exact .inst (Finset.Subset.refl _)
  | row d => exact absurd rfl (hE d)
  | index => exact .index (Finset.Subset.refl _)

theorem lift_grounded {f : Nat} {D : Definition} {e : Option Path} {E : Base}
    (hD : P.definitions[f]? = some D) (hw : BaseIn P (.of f) E) : Grounded P (E.lift D e) := by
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

theorem value_lift (hP : ProgramTyped P S) {Φ : Frame} {i : Instance} {D : Definition}
    {e : Option Path} (hD : P.definitionOf i = some D) (he : ∀ ρ, e = some ρ → Denotes P σ Φ ρ i)
    {v : Value} {T : Ty} (hw : WellFormed P (.of i.definition) T) (h : ValueTyped P S σ i.frame v T) :
    ValueTyped P S σ Φ v (T.lift D e) := by
  have hg := lift_grounded (e := e) hD hw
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
  · have hm := base_lift hP hD he (E := T.base) fun d e => hE ⟨d, e⟩
    cases T with
    | item E => exact value_moves h (.item hm)
    | list E n => exact value_moves h (.list hm)

/-! ## Operators -/

theorem amount_item {Φ : Frame} {k : Amount} {q : ℚ} :
    ItemTyped P S σ Φ (amount k q) (.scalar k.kind) := by
  cases k
  · exact .number
  · exact .ratio

theorem exact_item {Φ : Frame} {k : Amount} {q : ℚ} {v : Value} (h : exact k q = .value v) :
    ItemTyped P S σ Φ v (.scalar k.kind) := by
  unfold exact at h
  split at h <;> cases h
  exact amount_item

theorem divided_item {Φ : Frame} {k : Amount} {q d : ℚ} {v : Value} (h : divided k q d = .value v) :
    ItemTyped P S σ Φ v (.scalar k.kind) := by
  unfold divided at h
  split at h
  · cases h
  · exact exact_item h

theorem stepped_item {Φ : Frame} {k : Amount} {f : ℚ → Int} {q d : ℚ} {v : Value}
    (h : stepped k f q d = .value v) : ItemTyped P S σ Φ v (.scalar k.kind) := by
  unfold stepped at h
  split at h
  · exact exact_item h
  · cases h

theorem approximate_item {Φ : Frame} {δ : Precision} {k : Amount} {op : Operator} {x y : ℚ} {v : Value}
    (h : approximate δ k op x y = .value v) : ItemTyped P S σ Φ v (.scalar k.kind) := by
  unfold approximate at h
  split_ifs at h <;> exact exact_item h

theorem dated_item {Φ : Frame} {d : Date} {v : Value} (h : dated d = .value v) :
    ItemTyped P S σ Φ v .date := by
  unfold dated at h
  split at h <;> cases h
  exact .date

theorem datedRange_item {Φ : Frame} {a b : Date} {v : Value} (h : datedRange a b = .value v) :
    ItemTyped P S σ Φ v (.range (.scalar .date)) := by
  unfold datedRange at h
  split at h <;> cases h
  exact .range (R := .scalar .date) .date .date

theorem shiftDuration_item {Φ : Frame} {d : Date} {q : ℚ} {v : Value}
    (h : shiftDuration d q = .value v) : ItemTyped P S σ Φ v .date := by
  unfold shiftDuration at h
  split at h
  · exact dated_item h
  · cases h

theorem shiftCalendar_item {Φ : Frame} {d : Date} {q : ℚ} {v : Value}
    (h : shiftCalendar d q = .value v) : ItemTyped P S σ Φ v .date := by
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
    ItemTyped P S σ Φ v .boolean := by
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
    (h : ItemTyped P S σ Φ v (.scalar k)) : ∃ a q, k = Amount.kind a ∧ v = amount a q := by
  rcases hk with rfl | rfl
  · cases h with | @number _ q => exact ⟨.number, q, rfl, rfl⟩
  · cases h with | @ratio _ q => exact ⟨.ratio, q, rfl, rfl⟩

theorem kind_inj {a b : Amount} (h : a.kind = b.kind) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

theorem one_value {Φ : Frame} {vs : List Value} {E : Base}
    (h : List.Forall₂ (ItemTyped P S σ Φ) vs [E]) : ∃ u, vs = [u] ∧ ItemTyped P S σ Φ u E := by
  cases h with | cons h h' => cases h'; exact ⟨_, rfl, h⟩

theorem two_values {Φ : Frame} {vs : List Value} {E E' : Base}
    (h : List.Forall₂ (ItemTyped P S σ Φ) vs [E, E']) :
    ∃ u u', vs = [u, u'] ∧ ItemTyped P S σ Φ u E ∧ ItemTyped P S σ Φ u' E' := by
  cases h with | cons h h' => cases h' with | cons h' h'' => cases h''; exact ⟨_, _, rfl, h, h'⟩

/-- 8.2: a primitive on operands of its table has a value of its result. -/
theorem table {Φ : Frame} {δ : Precision} {op : Operator} {Es : List Base} {E : Base}
    {vs : List Value} {v : Value} (ht : Table op Es E) (hv : List.Forall₂ (ItemTyped P S σ Φ) vs Es)
    (h : apply δ op vs = some (.value v)) : ItemTyped P S σ Φ v E := by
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
  | calendar ho =>
    obtain ⟨u, rfl, hu⟩ := one_value hv
    cases hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl <;> exact datedRange_item (Option.some.inj h)

theorem base_item {Φ : Frame} {v : Value} {E : Base} (h : ItemTyped P S σ Φ v E) :
    ItemTyped P S σ Φ (base v) E.plain := by
  cases h with
  | boolean => exact .boolean
  | number => exact .number
  | ratio => exact .ratio
  | text => exact .text
  | date => exact .date
  | time => exact .time
  | measure => exact .number
  | range ha hb => exact .range ha hb
  | «instance» hi hd => exact .instance hi hd
  | row hi ht => exact .row hi ht
  | index hl hs hd hi hm hk => exact .index hl hs hd hi hm hk

theorem base_items {Φ : Frame} {vs : List Value} {Es : List Base}
    (h : List.Forall₂ (ItemTyped P S σ Φ) vs Es) :
    List.Forall₂ (ItemTyped P S σ Φ) (vs.map base) (Es.map Base.plain) := by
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
    (hv : List.Forall₂ (ItemTyped P S σ Φ) vs Es) (h : applied δ op vs = some (.value v)) :
    ItemTyped P S σ Φ v E := by
  rw [table_applied ht] at h
  exact table ht (base_items hv) h

/-! ## Keys -/

theorem order_self {a : Value} {k : Kind} {Φ : Frame} (hk : k.Ordered)
    (h : ItemTyped P S σ Φ a (.scalar k)) {x : Scalar} (hx : scalar a = some x) :
    x.order x ≠ none := by
  cases h with
  | number => cases hx; simp [Scalar.order]
  | ratio => cases hx; simp [Scalar.order]
  | text => exact absurd rfl hk
  | date => cases hx; simp [Scalar.order]
  | time => cases hx; simp [Scalar.order]

theorem alike_self (x : Scalar) : x.Alike x := by cases x <;> trivial

theorem scalar_is {Φ : Frame} {v : Value} {E : Base} {kind : KeyKind} (h : ItemTyped P S σ Φ v E)
    (hk : E.key = some kind) {x : Scalar} (hx : scalar (base v) = some x) : ScalarIs x kind := by
  cases h with
  | boolean => cases hx; cases hk; exact .boolean
  | number => cases hx; cases hk; exact .number
  | ratio => cases hx; cases hk; exact .ratio
  | text => cases hx; cases hk; exact .text
  | date => cases hx; cases hk; exact .date
  | time => cases hx; cases hk; exact .time
  | measure => cases hx; cases hk; exact .measure
  | range => cases hk
  | «instance» => cases hk
  | row => cases hk
  | index => cases hk

theorem scalar_base {v : Value} {x : Scalar} (hx : scalar v = some x) :
    scalar (base v) = some x := by
  cases v <;> exact hx

/-- A value of a type that is a part of a key, as a part of a key. -/
theorem part_is {Γ : Scope} {Φ : Frame} {v : Value} {E : Base} {part : KeyPart} {q : Part}
    (hw : BaseIn P Γ E) (h : ItemTyped P S σ Φ v E) (hp : E.IsPart part)
    (hq : Meaning.part (base v) = some q) : PartIs q part ∧ q.Comparable q := by
  obtain ⟨kind, range⟩ := part
  cases E with
  | range R =>
    obtain ⟨hk, hr⟩ := hp
    simp only at hk hr
    subst hr
    cases h with
    | @range _ a b _ ha hb =>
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
  | inst => obtain ⟨hk, _⟩ := hp; cases hk
  | row => obtain ⟨hk, _⟩ := hp; cases hk
  | index => obtain ⟨hk, _⟩ := hp; cases hk

theorem key_is {Γ : Scope} {Φ : Frame} {Es : List Base} {parts : List KeyPart}
    (hp : List.Forall₂ Base.IsPart Es parts) (hw : ∀ E ∈ Es, BaseIn P Γ E) : ∀ {vs : List Value}
    {key : List Part}, List.Forall₂ (ItemTyped P S σ Φ) vs Es →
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
    {parts : List KeyPart} {v : Value} (hi : InstanceTyped P S σ i) (hd : i.definition ∈ ds)
    (hk : List.Forall₂ PartIs key parts) (hc : ∀ q ∈ key, q.Comparable q)
    (h : entryOut i key = .value v) : ItemTyped P S σ Φ v (.index ds parts 1) := by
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

theorem instance_of {Φ : Frame} {v : Value} {ds : Finset Nat} (h : ItemTyped P S σ Φ v (.inst ds)) :
    ∃ i, v = .instance i ∧ InstanceTyped P S σ i ∧ i.definition ∈ ds := by
  cases h with | «instance» hi hd => exact ⟨_, rfl, hi, hd⟩

theorem lookup_item {Φ : Frame} {ds : Finset Nat} {parts : List KeyPart} {n : Nat}
    {es : List (Instance × List Part)} {key : List Part} {v : Value}
    (hes : ItemTyped P S σ Φ (.index es) (.index ds parts n)) (h : lookupOut es key = .value v) :
    ItemTyped P S σ Φ v (.inst ds) := by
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
    (hv : ∀ u ∈ vs, ItemTyped P S σ Φ u (.scalar k.kind))
    (h : fold δ .add (amount k 0) vs = some (.value v)) : ItemTyped P S σ Φ v (.scalar k.kind) :=
  fold_all (p := fun u => ItemTyped P S σ Φ u (.scalar k.kind))
    (fun _ _ _ ha hu hb => table (.additive (by simp) (by cases k <;> simp [Amount.kind, Kind.Numeric]))
      (.cons ha (.cons hu .nil)) hb) amount_item hv h

theorem product_item {Φ : Frame} {δ : Precision} {k : Amount} {vs : List Value} {v : Value}
    (hv : ∀ u ∈ vs, ItemTyped P S σ Φ u (.scalar k.kind))
    (h : fold δ .multiply (amount k 1) vs = some (.value v)) :
    ItemTyped P S σ Φ v (.scalar k.kind) := by
  refine fold_all (p := fun u => ItemTyped P S σ Φ u (.scalar k.kind))
    (fun _ _ _ ha hu hb => table ?_ (.cons ha (.cons hu .nil)) hb) amount_item hv h
  cases k
  · exact .product (.inl rfl)
  · exact .productRatio

theorem entries_of {Φ : Frame} {ds : Finset Nat} {parts : List KeyPart} {vs : List Value}
    (hv : ∀ u ∈ vs, ItemTyped P S σ Φ u (.index ds parts 1)) :
    (vs.flatMap entries).length ≤ vs.length ∧ ∀ e ∈ vs.flatMap entries,
      InstanceTyped P S σ e.1 ∧ e.1.definition ∈ ds ∧ List.Forall₂ PartIs e.2 parts := by
  induction vs with
  | nil => simp
  | cons u vs ih =>
    obtain ⟨h1, h2⟩ := ih fun w hw => hv w (List.mem_cons_of_mem _ hw)
    cases hv u List.mem_cons_self with
    | @index _ es _ _ _ hl _ _ hi hm hk =>
      rw [List.flatMap_cons]
      refine ⟨?_, fun e he => ?_⟩
      · simp only [List.length_append, List.length_cons, entries]
        omega
      · rcases List.mem_append.mp he with he | he
        · exact ⟨hi e he, hm e he, hk e he⟩
        · exact h2 e he

theorem index_item {Φ : Frame} {ds : Finset Nat} {parts : List KeyPart} {vs : List Value} {n : Nat}
    {v : Value} (hv : ∀ u ∈ vs, ItemTyped P S σ Φ u (.index ds parts 1)) (hn : vs.length ≤ n)
    (h : indexOut vs = .value v) : ItemTyped P S σ Φ v (.index ds parts n) := by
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
    ItemTyped P S σ Φ v .boolean := by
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
    (h : ValueTyped P S σ Φ (.list ls) (.list E n)) (hl : ls'.length ≤ ls.length)
    (hm : ∀ ℓ ∈ ls', ℓ ∈ ls) : ValueTyped P S σ Φ (.list ls') (.list E n) := by
  cases h with | list hn ht => exact .list (hl.trans hn) fun ℓ hℓ => ht ℓ (hm ℓ hℓ)

/-! ## Ranges, measures and request values -/

theorem ranged_item {Φ : Frame} {R : EndType} {a b v : Value}
    (ha : ItemTyped P S σ Φ a (EndType.base R)) (hb : ItemTyped P S σ Φ b (EndType.base R))
    (h : ranged a b = .value v) : ItemTyped P S σ Φ v (.range R) := by
  unfold ranged at h
  split at h <;> cases h
  · exact .range hb ha
  · exact .range ha hb

theorem measured_value {F : Nat} {w : Option Instance} {o : Option Outcome} {v : Value}
    (h : measured F w o = some (.value v)) :
    ∃ q, o = some (.value (.number q)) ∧ v = .measure q F w := by
  unfold measured at h
  split at h <;> cases h
  exact ⟨_, rfl, rfl⟩

theorem kept_value {δ : Precision} {op : Operator} {j : Nat} {vs : List Value} {v : Value}
    (h : kept' δ op j vs = some (.value v)) : ∃ q q' F w, vs[j]? = some (.measure q F w) ∧
      v = .measure q' F w ∧ applied δ op vs = some (.value (.number q')) := by
  unfold kept' at h
  split at h
  · rename_i q F w hj
    obtain ⟨q', he, rfl⟩ := measured_value h
    exact ⟨q, q', F, w, hj, rfl, he⟩
  · cases h

theorem inUnit_value {F : Nat} {w : Option Instance} {n scale : ℚ} {v : Value}
    (h : inUnit F w n scale = .value v) :
    v = .measure (n * scale) F w ∧ 0 < scale ∧ Fits (n * scale) := by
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

/-- A measure of an owner that the origin of its type names. -/
theorem measure_item {Φ : Frame} {q : ℚ} {m : MeasureType} {w : Option Instance}
    (hi : ∀ i, w = some i → InstanceTyped P S σ i)
    (hd : ∀ i, w = some i → Declares P m.family m.units i.definition)
    (ho : OwnedBy P σ Φ m.origin w) : ItemTyped P S σ Φ (.measure q m.family w) (.measure m) :=
  .measure hi hd ho

/-- The owners that a measure type of a frame may have. -/
structure Sizes (P : Program) (S : Signature) (σ : Request) (Φ : Frame) (m : MeasureType)
    (w : Option Instance) : Prop where
  typed : ∀ i, w = some i → InstanceTyped P S σ i
  declares : ∀ i, w = some i → Declares P m.family m.units i.definition
  owned : OwnedBy P σ Φ m.origin w

theorem sizes_item {Φ : Frame} {q : ℚ} {m : MeasureType} {w : Option Instance}
    (h : Sizes P S σ Φ m w) : ItemTyped P S σ Φ (.measure q m.family w) (.measure m) :=
  .measure h.typed h.declares h.owned

theorem item_sizes {Φ : Frame} {v : Value} {m : MeasureType} (h : ItemTyped P S σ Φ v (.measure m)) :
    ∃ q w, v = .measure q m.family w ∧ Sizes P S σ Φ m w := by
  cases h with | measure hi hd ho => exact ⟨_, _, rfl, hi, hd, ho⟩

theorem sizes_none {Φ : Frame} {m : MeasureType} (h : ∀ π ds, m.origin ≠ .one π ds) :
    Sizes P S σ Φ m none := by
  refine ⟨fun i h => (by cases h), fun i h => (by cases h), ?_⟩
  cases ho : m.origin with
  | none => rfl
  | one π ds => exact absurd ho (h π ds)
  | several => trivial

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
theorem given_item {Φ : Frame} {offset : Int} {F : Nat} {w : Option Instance} {scale : Nat → ℚ} :
    ∀ {g : GivenItem} {E : Base} {v : Value}, ItemShape P g E →
      (∀ m, E.measured = some m → m.family = F ∧ Sizes P S σ Φ m w) →
      itemOut offset F w scale g = .value v → ItemTyped P S σ Φ v E := by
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
    obtain ⟨rfl, -, -⟩ := inUnit_value h
    cases hs with
    | magnitude =>
      obtain ⟨rfl, hz⟩ := hm _ rfl
      exact sizes_item hz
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
      have hm' : ∀ m, (EndType.base R).measured = some m → m.family = F ∧ Sizes P S σ Φ m w := by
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
theorem given_typed {Φ : Frame} {offset : Int} {F : Nat} {w : Option Instance} {scale : Nat → ℚ}
    {g : Given} {T : Ty} {v : Value} (hs : Shape P g T)
    (hm : ∀ m, T.base.measured = some m → m.family = F ∧ Sizes P S σ Φ m w)
    (h : givenOut offset F w scale g = some (.value v)) : ValueTyped P S σ Φ v T := by
  cases hs with
  | item hi =>
    exact .item (given_item hi hm (Option.some.inj h))
  | @list items E n _ _ hl hi =>
    obtain ⟨vs, e, rfl⟩ := listOf_value (Option.some.inj h)
    have hlen := congrArg List.length e
    simp only [List.length_map] at hlen
    refine .list (by rw [List.length_map]; omega) fun ℓ hℓ => ?_
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hℓ
    have : Outcome.value u ∈ items.map (itemOut offset F w scale) := by
      rw [e]
      exact List.mem_map.mpr ⟨u, hu, rfl⟩
    obtain ⟨x, hx, hxu⟩ := List.mem_map.mp this
    exact .ready (.item (given_item (hi x hx) hm hxu))
  | rows => cases h

/-! ## What gives a parameter its outcome -/

/-- What binds a parameter is a typed term, or a veto term. -/
theorem argument_typed {i : Instance} {x : Nat} {Φ : Frame} {t : Term} (hi : InstanceTyped P S σ i)
    (ha : i.argument x = some (Φ, t)) :
    (∃ Γ, TermTyped P S σ Φ Γ t (S.parameter i.definition x) ∧
      Moves P σ Φ i.frame (S.parameter i.definition x) (S.parameter i.definition x)) ∨
    (IsVeto t ∧ ∃ Γ, FrameTyped P S σ Φ Γ) := by
  cases i with
  | root f => cases ha
  | row i l j f => cases ha
  | applied caller f n arguments providers =>
    have hi' := hi
    cases hi with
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
        exact .inl ⟨_, ⟨frame_of hi' rfl rfl, hT, native_literal hl hT⟩, moves_refl _ _⟩
      | false =>
        cases e
        by_cases hv : IsVeto s
        · exact .inr ⟨hv, _, hΦ⟩
        · obtain ⟨L, hT⟩ := hA.argument _ _ hm hv
          exact .inl ⟨_, ⟨frame_at hΦ L, hT, hp⟩,
            moves_free ⟨hA.free _ _ _ hm, hA.pathless _ _ hm hv⟩⟩

/-- A typed site of a veto term. -/
theorem veto_typed {Φ : Frame} {Γ : Scope} {t : Term} (hv : IsVeto t) (h : FrameTyped P S σ Φ Γ) :
    TermTyped P S σ Φ Γ t (.item .boolean) := by
  obtain ⟨message, rfl⟩ := hv
  exact ⟨h, .fits (T' := .item .boolean) .veto trivial (fits_refl _) trivial, native_veto⟩

theorem veto_outcome {Φ Φ' : Frame} {t : Term} {o : Outcome} {T : Ty} (hv : IsVeto t)
    (h : Evaluates P σ Φ t o) : OutcomeTyped P S σ Φ' o T := by
  obtain ⟨message, rfl⟩ := hv
  intro v e
  subst e
  cases h

/-- Sound in a frame: what is typed has an outcome of its type. -/
def Agrees (P : Program) (S : Signature) (σ : Request) (Φ : Frame) (t : Term) (o : Outcome) : Prop :=
  ∀ Γ T, TermTyped P S σ Φ Γ t T → OutcomeTyped P S σ Φ o T

theorem gives_argument {i : Instance} {x : Nat} {Φ : Frame} {t : Term} {o : Outcome}
    (hi : InstanceTyped P S σ i) (ha : i.argument x = some (Φ, t)) (he : Evaluates P σ Φ t o)
    (ih : Agrees P S σ Φ t o) : OutcomeTyped P S σ i.frame o (S.parameter i.definition x) := by
  rcases argument_typed hi ha with ⟨Γ, ht, hm⟩ | ⟨hv, -⟩
  · exact fun v e => value_moves (ih Γ _ ht v e) hm
  · exact veto_outcome hv he

/-- What is given and is not invalid has the shape of the type of its parameters. -/
theorem shaped (hσ : RequestTyped P S σ) {k : Key} {g : Given} {T : Ty} (hg : σ k = some g)
    (hT : Constrains P S k T) (h : g ≠ .invalid) : Shape P g T :=
  (hσ.shaped k g T hg hT).resolve_left h

theorem gives_request (hP : ProgramTyped P S) (hσ : RequestTyped P S σ) {i : Instance}
    {D : Definition} {x : Nat} {p : Parameter} {offset : Int} {g : Given} {o : Outcome}
    (hi : InstanceTyped P S σ i) (hD : P.definitionOf i = some D) (hp : D.parameters[x]? = some p)
    (ha : i.argument x = none) (hg : σ (i.path ++ [.label p.label]) = some g)
    (hm : p.measure = none) (h : givenOut offset 0 none (fun _ => 0) g = some o) :
    OutcomeTyped P S σ i.frame o (S.parameter i.definition x) := by
  intro v e
  subst e
  have hf := ((hP.definitions _ D hD).parameters x p hp).fits
  refine given_typed (shaped hσ hg (constrained hi hD hp ha) ?_) (fun m hm' => ?_) h
  · rintro rfl
    cases h
  by_cases ho : ∃ π ds, m.origin = .one π ds
  · obtain ⟨π, ds, ho⟩ := ho
    obtain ⟨ω, hω, -⟩ := hf.owned m π ds hm' ho
    cases hm.symm.trans hω
  · cases hm.symm.trans (hf.unowned m hm' fun π ds e => ho ⟨π, ds, e⟩)

/-- The owner of the measures of a parameter. -/
theorem owner_typed (hP : ProgramTyped P S) {i : Instance} {D : Definition} {x : Nat} {p : Parameter}
    {F : Nat} {ω : Option Term} (hi : InstanceTyped P S σ i) (hD : P.definitionOf i = some D)
    (hp : D.parameters[x]? = some p) (hm : p.measure = some (F, ω)) :
    ∃ m, (S.parameter i.definition x).base.measured = some m ∧ m.family = F ∧
      ((ω = none ∧ ∀ π ds, m.origin ≠ .one π ds) ∨
        ∃ e π ds, ω = some e ∧ m.origin = .one π ds ∧ e.path = some π ∧
          TermTyped P S σ i.frame (.of i.definition) e (.item (.inst ds))) := by
  have hf := ((hP.definitions _ D hD).parameters x p hp).fits
  cases hT : (S.parameter i.definition x).base.measured with
  | none => cases hm.symm.trans (hf.plain hT)
  | some m =>
    refine ⟨m, rfl, ?_⟩
    by_cases ho : ∃ π ds, m.origin = .one π ds
    · obtain ⟨π, ds, ho⟩ := ho
      obtain ⟨e, he, hπ, L, -, ht⟩ := hf.owned m π ds hT ho
      cases hm.symm.trans he
      exact ⟨rfl, .inr ⟨e, π, ds, rfl, ho, hπ, frame_of hi rfl rfl, ht, native_path hπ⟩⟩
    · have ho : ∀ π ds, m.origin ≠ .one π ds := fun π ds e => ho ⟨π, ds, e⟩
      cases hm.symm.trans (hf.unowned m hT ho)
      exact ⟨rfl, .inl ⟨rfl, ho⟩⟩

/-- A measure type that a type has is well formed with it. -/
theorem measured_in {Γ : Scope} {T : Ty} {m : MeasureType} (hw : WellFormed P Γ T)
    (h : T.base.measured = some m) : MeasureIn P Γ m := by
  unfold WellFormed at hw
  cases hb : T.base with
  | measure m' => rw [hb] at hw h; cases h; exact hw
  | range R =>
    rw [hb] at hw h
    cases R with
    | scalar => cases h
    | measure m' => cases h; exact hw
  | boolean => rw [hb] at h; cases h
  | scalar => rw [hb] at h; cases h
  | inst => rw [hb] at h; cases h
  | row => rw [hb] at h; cases h
  | index => rw [hb] at h; cases h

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

/-- A value within the limits, also in what it holds. -/
inductive Good : Value → Prop
  | boolean {b} : Good (.boolean b)
  | number {q} : Fits q → Good (.number q)
  | ratio {q} : Fits q → Good (.ratio q)
  | text {s} : IsText s → Good (.text s)
  | date {d : Date} : d.Valid → Good (.date d)
  | time {t : Time} : t.Valid → Good (.time t)
  | measure {q F w} : Fits q → (∀ i, w = some i → GoodInstance i) → Good (.measure q F w)
  | range {a b} : Good a → Good b → InOrder (.range a b) → Good (.range a b)
  | instance {i} : GoodInstance i → Good (.instance i)
  | index {es : List (Instance × List Part)} : (∀ e ∈ es, GoodInstance e.1) →
      (∀ e ∈ es, ∀ part ∈ e.2, part.Within) → Good (.index es)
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
  | index h h' => exact .index h h'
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

theorem divided_good {k : Amount} {q d : ℚ} {v : Value} (h : divided k q d = .value v) : Good v := by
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
    obtain ⟨q, hq, e⟩ := Option.map_eq_some_iff.mp h
    cases e
    exact .number (months_fit hq)
  case h_11 =>
    cases h
    exact (good_ends (hvs _ (List.mem_singleton_self _))).1
  case h_12 =>
    cases h
    exact (good_ends (hvs _ (List.mem_singleton_self _))).2
  case h_13 => exact boolean_good (holds_boolean (Option.some.inj h))
  case h_14 =>
    exact ranged_good (hvs _ (by simp)) (hvs _ (by simp)) (Option.some.inj h)
  case h_15 =>
    have h := Option.some.inj h
    split at h
    · exact boolean_good (holds_boolean h)
    · cases h
  case h_16 => exact boolean_good (ordered_boolean h)
  case h_17 => exact boolean_good (ordered_boolean h)
  case h_18 => cases h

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
      refine .index (by simpa using hi) fun e hm => ?_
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
        | index hi _ => exact .instance (hi e hm)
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
  | index hi hp => exact ⟨hi e he, hp e he⟩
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
    · split at h <;> cases h
      exact .index (fun e he => (entries_good hvs e he).1) fun e he => (entries_good hvs e he).2
    · cases h
  · rename_i k
    split at h
    · cases h
    · have := amount_good (k := k) (n := 1) (by norm_num)
      exact fold_good (by exact_mod_cast this) hvs h
  · cases h

end MeaningTypes

open MeaningTypes in
/-- In a typed frame, the binding of an implicit parameter is a typed term of its type. -/
theorem bindings_typed {P : Program} {S : Signature} {σ : Request} : BindingsTyped P S σ :=
  fun hP _ _ g h => bindings hP h g

end Lemma.Meaning
