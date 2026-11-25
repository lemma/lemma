import Proofs.Derivations
import Proofs.Meaning
import Proofs.MeaningTypesSteps

/-! Units and owners (`CORE.md` 12, theorem 1 with its corollaries, and theorem 6). They follow from
soundness. -/

namespace Lemma.Meaning

namespace Owners

variable {P : Program} {S : Signature} {σ : Request}

/-! ## Typed terms -/

theorem fits_refl (T : Ty) : T.Fits T := by
  cases T with
  | item E => exact .item .same
  | list E n => exact .list .same le_rfl

theorem native_part {d : Option Nat} {t s : Term} (h : Native P d t) (hs : s ∈ t.parts) :
    Native P d s := fun f n a p ho => h f n a p (.part hs ho)

/-- A part of a typed term, with a type of its own. -/
theorem typed_part {Φ : Frame} {Γ : Scope} {t s : Term} {T T' : Ty} (h : TermTyped P S σ Φ Γ t T)
    (hs : s ∈ t.parts) (ht : HasType P S Γ s T') : TermTyped P S σ Φ Γ s T' :=
  ⟨h.frame, ht, native_part h.native hs⟩

theorem sound (hP : ProgramTyped P S) (hσ : RequestTyped P S σ) {Φ : Frame} {Γ : Scope} {t : Term}
    {T : Ty} {v : Value} (h : TermTyped P S σ Φ Γ t T) (he : Evaluates P σ Φ t (.value v)) :
    ValueTyped P S σ Φ v T := soundness hP hσ Φ Γ t T _ h he v rfl

theorem typed_item {Φ : Frame} {v : Value} {E : Base} (h : ValueTyped P S σ Φ v (.item E)) :
    ItemTyped P S σ Φ v E := by
  cases h with | item h => exact h

theorem sound_item (hP : ProgramTyped P S) (hσ : RequestTyped P S σ) {Φ : Frame} {Γ : Scope}
    {t : Term} {E : Base} {v : Value} (h : TermTyped P S σ Φ Γ t (.item E))
    (he : Evaluates P σ Φ t (.value v)) : ItemTyped P S σ Φ v E := typed_item (sound hP hσ h he)

theorem has_typed (hP : ProgramTyped P S) (hσ : RequestTyped P S σ) {Φ : Frame} {v : Value} {T : Ty}
    (h : Has P S σ Φ v T) : ValueTyped P S σ Φ v T := by
  cases h with
  | term ht he => exact sound hP hσ ht he
  | parameter hs ht hd ho => exact parameter_soundness hP hσ _ _ _ _ hs ht hd _ ho

/-- The value of an instance type is a typed instance of it. -/
theorem instance_typed {Φ : Frame} {i : Instance} {ds : Finset Nat}
    (h : ItemTyped P S σ Φ (.instance i) (.inst ds)) : InstanceTyped P S σ i ∧ i.definition ∈ ds := by
  cases h with | «instance» hi hd => exact ⟨hi, hd⟩

/-- The instance frame of a typed instance. -/
theorem frame_typed {i : Instance} (h : InstanceTyped P S σ i) :
    FrameTyped P S σ i.frame (.of i.definition) :=
  .mk h rfl rfl fun k ℓ T hk _ => by simp at hk

/-! ## Transport -/

theorem declares_mono {F f : Nat} {U U' : Finset Nat} (hU : U ⊆ U') (h : Declares P F U' f) :
    Declares P F U f := ⟨h.1, fun u hu => h.2 u (hU hu)⟩

theorem owned_moves {Φ' Φ : Frame} {o' o : Origin} {w : Option Instance}
    (h : OriginMoves P σ Φ' Φ o' o) (hw : OwnedBy P σ Φ' o' w) : OwnedBy P σ Φ o w := by
  cases h with
  | none => exact hw
  | one hs hd =>
    obtain ⟨i, rfl, hi, hi'⟩ := hw
    exact ⟨i, rfl, hs hi, hd i hi'⟩
  | several => exact trivial

theorem measure_moves {Φ' Φ : Frame} {a b : MeasureType} {v : Value}
    (h : MeasureMoves P σ Φ' Φ a b) (hv : ItemTyped P S σ Φ' v (.measure a)) :
    ItemTyped P S σ Φ v (.measure b) := by
  obtain ⟨hF, hU, ho⟩ := h
  cases hv with
  | measure hi hd hw =>
    rw [hF] at hd ⊢
    exact .measure hi (fun i e => declares_mono hU (hd i e)) (owned_moves ho hw)

theorem scalar_moves {Φ' Φ : Frame} {k : Kind} {v : Value}
    (hv : ItemTyped P S σ Φ' v (.scalar k)) : ItemTyped P S σ Φ v (.scalar k) := by
  cases hv <;> constructor

theorem item_moves {Φ' Φ : Frame} {E' E : Base} {v : Value} (h : BaseMoves P σ Φ' Φ E' E)
    (hv : ItemTyped P S σ Φ' v E') : ItemTyped P S σ Φ v E := by
  cases h with
  | boolean => cases hv; exact .boolean
  | scalar => exact scalar_moves hv
  | measure hm => exact measure_moves hm hv
  | rangeScalar =>
    cases hv with | range ha hb => exact .range (R := .scalar _) (scalar_moves ha) (scalar_moves hb)
  | rangeMeasure hm =>
    cases hv with
    | range ha hb => exact .range (R := .measure _) (measure_moves hm ha) (measure_moves hm hb)
  | inst hs =>
    obtain ⟨i, rfl, hi, hd⟩ : ∃ i, v = .instance i ∧ InstanceTyped P S σ i ∧ i.definition ∈ _ := by
      cases hv with | «instance» hi hd => exact ⟨_, rfl, hi, hd⟩
    exact .instance hi (hs hd)
  | row he => cases hv with | row hi ht => exact .row (he.symm.trans hi) ht
  | index hs =>
    cases hv with
    | index hn ho hd hi hds hp => exact .index hn ho hd hi (fun e he => hs (hds e he)) hp

theorem origin_trans {Φ'' Φ' Φ : Frame} {a b c : Origin} (h : OriginMoves P σ Φ'' Φ' a b)
    (h' : OriginMoves P σ Φ' Φ b c) : OriginMoves P σ Φ'' Φ a c := by
  cases h' with
  | none => cases h; exact .none
  | one hs hd => cases h with | one hs' hd' => exact .one (hs'.trans hs) fun i hi => hd i (hd' i hi)
  | several => exact .several

theorem measure_trans {Φ'' Φ' Φ : Frame} {a b c : MeasureType} (h : MeasureMoves P σ Φ'' Φ' a b)
    (h' : MeasureMoves P σ Φ' Φ b c) : MeasureMoves P σ Φ'' Φ a c :=
  ⟨h.family.trans h'.family, h'.units.trans h.units, origin_trans h.origin h'.origin⟩

theorem base_trans {Φ'' Φ' Φ : Frame} {a b c : Base} (h : BaseMoves P σ Φ'' Φ' a b)
    (h' : BaseMoves P σ Φ' Φ b c) : BaseMoves P σ Φ'' Φ a c := by
  cases h' with
  | boolean => cases h; exact .boolean
  | scalar => cases h; exact .scalar
  | measure hm => cases h with | measure hm' => exact .measure (measure_trans hm' hm)
  | rangeScalar => cases h; exact .rangeScalar
  | rangeMeasure hm => cases h with | rangeMeasure hm' => exact .rangeMeasure (measure_trans hm' hm)
  | inst hs => cases h with | inst hs' => exact .inst (hs'.trans hs)
  | row he => cases h with | row he' => exact .row (he'.trans he)
  | index hs => cases h with | index hs' => exact .index (hs'.trans hs)

theorem thunk_item_moves {Φ' Φ : Frame} {E : Base} {ℓ : Thunk} (hm : BaseMoves P σ Φ' Φ E E)
    (h : ThunkTyped P S σ Φ' ℓ (.item E)) : ThunkTyped P S σ Φ ℓ (.item E) := by
  cases h with
  | ready hv => exact .ready (.item (item_moves hm (typed_item hv)))
  | term hΦ ht hn hE => cases hE with | item hE => exact .term hΦ ht hn (.item (base_trans hE hm))
  | veto hΦ => exact .veto hΦ

theorem thunk_moves {Φ' Φ : Frame} {T : Ty} {ℓ : Thunk} (hm : BaseMoves P σ Φ' Φ T.base T.base)
    (h : ThunkTyped P S σ Φ' ℓ T) : ThunkTyped P S σ Φ ℓ T := by
  cases T with
  | item E => exact thunk_item_moves hm h
  | list E n =>
    cases h with
    | ready hv =>
      cases hv with
      | list hn he => exact .ready (.list hn fun x hx => thunk_item_moves hm (he x hx))
    | term hΦ ht hn hE =>
      cases hE with | list hE => exact .term hΦ ht hn (.list (base_trans hE hm))
    | veto hΦ => exact .veto hΦ

/-! ## A frame with a variable more -/

theorem bound_extend {Φ : Frame} {ℓ x : Thunk} {k : Nat} (h : Φ.bound[k]? = some x) :
    (Φ.extend ℓ).bound[k]? = some x := by
  have append : ∀ ρ : List Thunk, ρ[k]? = some x → (ρ ++ [ℓ])[k]? = some x := fun ρ h => by
    obtain ⟨hk, _⟩ := List.getElem?_eq_some_iff.mp h
    rw [List.getElem?_append_left hk, h]
  cases Φ with
  | root => exact h
  | mk i ρ => exact append ρ h
  | provider i ρ => exact append ρ h

theorem inst_extend {Φ : Frame} {ℓ : Thunk} : (Φ.extend ℓ).inst = Φ.inst := by
  cases Φ <;> rfl

theorem labels_extend {Φ : Frame} {ℓ : Thunk} : ∀ (labels : List Nat) {t : Term},
    (∀ o, Evaluates P σ Φ t o → Evaluates P σ (Φ.extend ℓ) t o) → ∀ {o},
    Evaluates P σ Φ (labels.foldl .project t) o →
    Evaluates P σ (Φ.extend ℓ) (labels.foldl .project t) o
  | [], _, h, _, he => h _ he
  | _ :: labels, _, h, _, he => labels_extend labels (fun o he => by
      cases he with
      | project hi hD hf ht => exact .project (h _ hi) hD hf ht
      | noInstance hr => exact .noInstance (h _ hr)) he

theorem denotes_extend {Φ : Frame} {ℓ : Thunk} {π : Path} {i : Instance} (h : Denotes P σ Φ π i) :
    Denotes P σ (Φ.extend ℓ) π i := by
  refine labels_extend π.labels (fun o he => ?_) h
  cases hr : π.root with
  | self =>
    rw [hr] at he
    cases he with | self hi => exact .self (inst_extend.trans hi)
  | parameter x =>
    rw [hr] at he
    cases he with | parameter hi hD hp hg hf => exact .parameter (inst_extend.trans hi) hD hp hg hf
  | result r =>
    rw [hr] at he
    cases he with | result hi hD hq hb => exact .result (inst_extend.trans hi) hD hq hb
  | binder k =>
    rw [hr] at he
    cases he with | binder hk hf => exact .binder (bound_extend hk) hf

theorem measure_extend {Φ : Frame} {ℓ : Thunk} (m : MeasureType) :
    MeasureMoves P σ Φ (Φ.extend ℓ) m m := by
  refine ⟨rfl, Finset.Subset.refl _, ?_⟩
  cases m.origin with
  | none => exact .none
  | one π ds => exact .one (Finset.Subset.refl _) fun i hi => denotes_extend hi
  | several => exact .several

theorem base_extend {Φ : Frame} {ℓ : Thunk} (E : Base) : BaseMoves P σ Φ (Φ.extend ℓ) E E := by
  cases E with
  | boolean => exact .boolean
  | scalar k => exact .scalar
  | measure m => exact .measure (measure_extend m)
  | range R =>
    cases R with
    | scalar k => exact .rangeScalar
    | measure m => exact .rangeMeasure (measure_extend m)
  | inst ds => exact .inst (Finset.Subset.refl _)
  | row d => exact .row inst_extend.symm
  | index ds parts n => exact .index (Finset.Subset.refl _)

/-- The frame of an element of a list is typed for the scope of the body. -/
theorem bind_typed {Φ : Frame} {Γ : Scope} {ℓ : Thunk} {E : Base} (h : FrameTyped P S σ Φ Γ)
    (hΓ : Γ.definition ≠ none) (hℓ : ThunkTyped P S σ Φ ℓ (.item E)) :
    FrameTyped P S σ (Φ.extend ℓ) (Γ.bind E) := by
  have all : ∀ ρ : List Thunk, ρ.length = Γ.binders.length →
      (∀ (k : Nat) ℓ T, ρ[k]? = some ℓ → Γ.binders[k]? = some T → ThunkTyped P S σ Φ ℓ T) →
      ∀ (k : Nat) ℓ' T, (ρ ++ [ℓ])[k]? = some ℓ' → (Γ.bind E).binders[k]? = some T →
        ThunkTyped P S σ (Φ.extend ℓ) ℓ' T := by
    intro ρ hl ht k ℓ' T hk hT
    replace hT : (Γ.binders ++ [.item E])[k]? = some T := hT
    by_cases hlt : k < ρ.length
    · rw [List.getElem?_append_left hlt] at hk
      rw [List.getElem?_append_left (hl ▸ hlt)] at hT
      exact thunk_moves (base_extend _) (ht k ℓ' T hk hT)
    · rw [List.getElem?_append_right (not_lt.mp hlt)] at hk
      rw [List.getElem?_append_right (hl ▸ not_lt.mp hlt), ← hl] at hT
      cases hn : k - ρ.length with
      | zero =>
        rw [hn] at hk hT
        cases hk
        cases hT
        exact thunk_moves (base_extend _) hℓ
      | succ n =>
        rw [hn] at hk
        simp at hk
  cases h with
  | root => exact absurd rfl hΓ
  | mk hi hd hl ht =>
    exact .mk hi hd (by simp [Scope.bind, hl]) (all _ hl ht)
  | provider hi hd hl ht =>
    exact .provider hi hd (by simp [Scope.bind, hl]) (all _ hl ht)

/-! ## Values that are had -/

theorem thunk_value (hP : ProgramTyped P S) (hσ : RequestTyped P S σ) {Φ : Frame} {ℓ : Thunk}
    {v : Value} {E : Base} (h : ThunkTyped P S σ Φ ℓ (.item E)) (hf : Forces P σ ℓ (.value v)) :
    ItemTyped P S σ Φ v E := by
  cases h with
  | ready hv => cases hf; exact typed_item hv
  | term hΦ ht hn hE =>
    cases hE with
    | item hE => cases hf with | term he => exact item_moves hE (sound_item hP hσ ⟨hΦ, ht, hn⟩ he)
  | veto hΦ => cases hf with | term he => cases he

/-- What a typed value yields is of its type but for lists, or it is a list. -/
theorem yields_typed (hP : ProgramTyped P S) (hσ : RequestTyped P S σ) {Φ : Frame} {v u : Value}
    {T : Ty} (hv : ValueTyped P S σ Φ v T) (hy : Yields P σ v u) :
    ItemTyped P S σ Φ u T.base ∨ ∃ ls, u = .list ls := by
  cases hy with
  | self =>
    cases hv with
    | item h => exact .inl h
    | list => exact .inr ⟨_, rfl⟩
  | element hm hf =>
    cases hv with
    | item h => cases h
    | list _ ht => exact .inl (thunk_value hP hσ (ht _ hm) hf)

theorem end_measured {R : EndType} {m : MeasureType} (h : R.base.measured = some m) :
    (Base.range R).measured = some m := by
  cases R with
  | scalar k => cases h
  | measure m' => exact h

/-- A measure of a type has its family, an owner of its origin, and that declares its units. -/
theorem measure_known {Φ : Frame} {v : Value} {E : Base} {F : Nat} {w : Option Instance}
    (h : ItemTyped P S σ Φ v E) (hm : HasMeasure v F w) : ∃ m, E.measured = some m ∧
      F = m.family ∧ OwnedBy P σ Φ m.origin w ∧
      ∀ i, w = some i → InstanceTyped P S σ i ∧ Declares P m.family m.units i.definition := by
  induction hm generalizing E with
  | measure =>
    cases h with | measure hi hd ho => exact ⟨_, rfl, rfl, ho, fun i e => ⟨hi i e, hd i e⟩⟩
  | lower _ ih =>
    cases h with
    | range ha hb =>
      obtain ⟨m, hE, rest⟩ := ih ha
      exact ⟨m, end_measured hE, rest⟩
  | upper _ ih =>
    cases h with
    | range ha hb =>
      obtain ⟨m, hE, rest⟩ := ih hb
      exact ⟨m, end_measured hE, rest⟩

theorem measure_typed {Φ : Frame} {q : ℚ} {F : Nat} {w : Option Instance} {m : MeasureType}
    (h : ItemTyped P S σ Φ (.measure q F w) (.measure m)) :
    F = m.family ∧ OwnedBy P σ Φ m.origin w ∧
      ∀ i, w = some i → InstanceTyped P S σ i ∧ Declares P m.family m.units i.definition := by
  obtain ⟨m', hm, rest⟩ := measure_known h .measure
  cases hm
  exact rest

/-- A value has a measure only of the family that its type has. -/
theorem family_of {Φ : Frame} {v : Value} {T : Ty} {F G : Nat} {w : Option Instance}
    (h : ValueTyped P S σ Φ v T)
    (hT : ∀ E m, T = .item E → E.measured = some m → m.family = F) (hm : HasMeasure v G w) :
    G = F := by
  cases h with
  | item h =>
    obtain ⟨m, hE, hF, -⟩ := measure_known h hm
    exact hF.trans (hT _ m rfl hE)
  | list => cases hm

/-! ## Owners of a `keep` -/

theorem owner_unique {Φ : Frame} {o : Origin} {w w' : Option Instance} (ho : o ≠ .several)
    (h : OwnedBy P σ Φ o w) (h' : OwnedBy P σ Φ o w') : w' = w := by
  cases o with
  | none => exact Eq.trans (b := none) h' (Eq.symm h)
  | one π ds =>
    obtain ⟨i, rfl, -, hi⟩ := h
    obtain ⟨j, rfl, -, hj⟩ := h'
    cases Evaluates.unique hi hj
    rfl
  | several => exact absurd rfl ho

theorem keep_operand (hP : ProgramTyped P S) (hσ : RequestTyped P S σ) {Φ : Frame} {Γ : Scope}
    {t a : Term} {T : Ty} {F₀ F F' : Nat} {U : Finset Nat} {o o₁ : Origin} {q q' : ℚ}
    {w w' : Option Instance} (h : TermTyped P S σ Φ Γ t T) (ha : a ∈ t.parts)
    (hT : HasType P S Γ a (.item (.measure ⟨F₀, U, o₁⟩)))
    (hr : ValueTyped P S σ Φ (.measure q F w) (.item (.measure ⟨F₀, U, o⟩))) (ho : o ≠ .several)
    (h₁ : o₁ = o ∨ o₁ = .none) (he : Evaluates P σ Φ a (.value (.measure q' F' w'))) :
    F' = F ∧ (w' = w ∨ w' = none) := by
  obtain ⟨hF, hw, -⟩ := measure_typed (typed_item hr)
  obtain ⟨hF', hw', -⟩ := measure_typed (sound_item hP hσ (typed_part h ha hT) he)
  refine ⟨hF'.trans hF.symm, ?_⟩
  rcases h₁ with rfl | rfl
  · exact .inl (owner_unique ho hw hw')
  · exact .inr hw'

theorem no_scalar (hP : ProgramTyped P S) (hσ : RequestTyped P S σ) {Φ : Frame} {Γ : Scope}
    {t a : Term} {T : Ty} {k : Kind} {q : ℚ} {F : Nat} {w : Option Instance}
    (h : TermTyped P S σ Φ Γ t T) (ha : a ∈ t.parts) (hT : HasType P S Γ a (.item (.scalar k)))
    (he : Evaluates P σ Φ a (.value (.measure q F w))) : False := by
  cases sound_item hP hσ (typed_part h ha hT) he

/-! ## What is read -/

theorem walk_sites {stops ends : Analysis → Prop} {w : Prop} {ss : List Site} {rs : List Read}
    (h : Walk stops ends w ss rs) {r : Read} (hr : r ∈ rs) : r.site ∈ ss := by
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp hr
  exact List.mem_of_getElem? (h.site n r hn)

theorem strictly_sites {ss : List Site} {f : List Value → Option Outcome} {a : Analysis}
    {rs : List Read} (h : Strictly ss f a rs) {r : Read} (hr : r ∈ rs) : r.site ∈ ss := by
  cases h with | mk hw _ => exact walk_sites hw hr

theorem terms_sites {Φ : Frame} {es : List Term} {f : List Value → Option Outcome} {a : Analysis}
    {rs : List Read} (h : Strictly (es.map fun e => .term Φ e) f a rs) {r : Read} (hr : r ∈ rs) :
    ∃ e ∈ es, r.site = .term Φ e := by
  obtain ⟨e, he, hs⟩ := List.mem_map.mp (strictly_sites h hr)
  exact ⟨e, he, hs.symm⟩

/-- A read is the head, or one of what depends on its value. -/
theorem headed_reads {s : Site} {rest : Value → Analysis → List Read → Prop} {a : Analysis}
    {rs : List Read} (h : Headed s rest a rs) {r : Read} (hr : r ∈ rs) : r.site = s ∨
      ∃ v b rs', rest v b rs' ∧ r ∈ rs' ∧ ∃ x ∈ rs, x.site = s ∧ x.analysis.outcome = .value v := by
  cases h with
  | value hv hrest =>
    rcases List.mem_cons.mp hr with rfl | hr
    · exact .inl rfl
    · exact .inr ⟨_, _, _, hrest, hr, _, List.mem_cons_self, rfl, hv⟩
  | veto _ =>
    cases List.mem_singleton.mp hr
    exact .inl rfl

theorem owned_reads {Φ : Frame} {ω : Option Term}
    {rest : Option Instance → Analysis → List Read → Prop} {a : Analysis} {rs : List Read}
    (h : Owned Φ ω rest a rs) {r : Read} (hr : r ∈ rs) :
    (∃ e, ω = some e ∧ r.site = .term Φ e) ∨ ∃ w b rs', rest w b rs' ∧ r ∈ rs' := by
  cases h with
  | nobody _ hrest => exact .inr ⟨_, _, _, hrest, hr⟩
  | somebody he hh =>
    rcases headed_reads hh hr with hs | ⟨v, b, rs', ⟨w, -, hrest⟩, hr, -⟩
    · exact .inl ⟨_, he, hs⟩
    · exact .inr ⟨_, _, _, hrest, hr⟩

/-- The measures that a read gives are of the family. -/
def Of (F : Nat) (r : Read) : Prop :=
  ∀ v G w, r.analysis.outcome = .value v → HasMeasure v G w → G = F

theorem read_of (hP : ProgramTyped P S) (hσ : RequestTyped P S σ) {Φ : Frame} {Γ : Scope} {e : Term}
    {T : Ty} {F : Nat} {r : Read} (hd : Derives P σ r.site r.analysis) (hs : r.site = .term Φ e)
    (ht : TermTyped P S σ Φ Γ e T)
    (hT : ∀ E m, T = .item E → E.measured = some m → m.family = F) : Of F r := by
  intro v G w hv hm
  rw [hs] at hd
  exact family_of (sound hP hσ ht (hv ▸ hd.evaluates)) hT hm

/-- The terms have types that are not of lists, with measures of one family. -/
def Family (P : Program) (S : Signature) (Γ : Scope) (es : List Term) (F : Nat) : Prop :=
  ∀ e ∈ es, ∃ E, HasType P S Γ e (.item E) ∧ ∀ m, E.measured = some m → m.family = F

theorem reads_family (hP : ProgramTyped P S) (hσ : RequestTyped P S σ) {Φ : Frame} {Γ : Scope}
    {t : Term} {T : Ty} {es : List Term} {F : Nat} {r : Read} (ht : TermTyped P S σ Φ Γ t T)
    (hes : ∀ e ∈ es, e ∈ t.parts) (hF : Family P S Γ es F) (hd : Derives P σ r.site r.analysis)
    (hs : ∃ e ∈ es, r.site = .term Φ e) : Of F r := by
  obtain ⟨e, he, hs⟩ := hs
  obtain ⟨E, hE, hm⟩ := hF e he
  exact read_of hP hσ hd hs (typed_part ht (hes e he) hE) fun E' m h h' => by cases h; exact hm m h'

theorem family_one {Γ : Scope} {a : Term} {E : Base} {F : Nat} (ha : HasType P S Γ a (.item E))
    (hE : ∀ m, E.measured = some m → m.family = F) : Family P S Γ [a] F := by
  intro e he
  cases List.mem_singleton.mp he
  exact ⟨E, ha, hE⟩

theorem family_two {Γ : Scope} {a b : Term} {E E' : Base} {F : Nat}
    (ha : HasType P S Γ a (.item E)) (hE : ∀ m, E.measured = some m → m.family = F)
    (hb : HasType P S Γ b (.item E')) (hE' : ∀ m, E'.measured = some m → m.family = F) :
    Family P S Γ [a, b] F := by
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact ⟨E, ha, hE⟩
  · cases List.mem_singleton.mp he
    exact ⟨E', hb, hE'⟩

theorem of_measure {F : Nat} {U : Finset Nat} {o : Origin} (m : MeasureType)
    (h : (Base.measure ⟨F, U, o⟩).measured = some m) : m.family = F := by
  cases h; rfl

theorem of_range {F : Nat} {U : Finset Nat} {o : Origin} (m : MeasureType)
    (h : (Base.range (.measure ⟨F, U, o⟩)).measured = some m) : m.family = F := by
  cases h; rfl

theorem of_scalar {k : Kind} {F : Nat} (m : MeasureType) (h : (Base.scalar k).measured = some m) :
    m.family = F := nomatch h

theorem types_in {Γ : Scope} {es : List Term} {Es : List Base} (h : HasTypes P S Γ es Es) :
    ∀ e ∈ es, ∃ E ∈ Es, HasType P S Γ e (.item E) := by
  induction es generalizing Es with
  | nil => intro e he; cases he
  | cons x es ih =>
    cases h with
    | cons hx hes =>
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨_, List.mem_cons_self, hx⟩
      · obtain ⟨E, hE, ht⟩ := ih hes e he
        exact ⟨E, List.mem_cons_of_mem _ hE, ht⟩

/-- The operator table takes no measures. -/
theorem table_plain {op : Operator} {Es : List Base} {E : Base} (h : Table op Es E) :
    ∀ E' ∈ Es, E'.measured = none := by
  cases h <;> simp [Base.measured]

theorem primitive_family {Γ : Scope} {op : Operator} {es : List Term} {T : Ty}
    (h : RuleType P S Γ (.primitive op es) T) (ht : TakesOneFamily (.primitive op es)) :
    ∃ F, Family P S Γ es F := by
  cases h with
  | plain _ hes htab =>
    refine ⟨0, fun e he => ?_⟩
    obtain ⟨E, hE, hT⟩ := types_in hes e he
    exact ⟨E, hT, fun m hm => by rw [table_plain htab E hE] at hm; cases hm⟩
  | comparison _ ha hb => exact ⟨_, family_two ha of_measure hb of_measure⟩
  | scaling hop => simp [Scaling] at hop; simp [TakesOneFamily, Comparison] at ht; grind
  | @range _ a b R ha hb =>
    cases R with
    | scalar k => exact ⟨0, family_two ha of_scalar hb of_scalar⟩
    | measure m => exact ⟨_, family_two ha of_measure hb of_measure⟩
  | member ha hb => exact ⟨0, family_two ha of_scalar hb fun m hm => nomatch hm⟩
  | memberMeasure ha hb => exact ⟨_, family_two ha of_measure hb of_range⟩
  | _ => simp [TakesOneFamily, Comparison] at ht

theorem keep_family {Γ : Scope} {op : Operator} {es : List Term} {j : Nat} {T : Ty}
    (h : RuleType P S Γ (.keep op es j) T) : ∃ F, Family P S Γ es F := by
  cases h with
  | keepSum _ ha hb => exact ⟨_, family_two ha of_measure hb of_measure⟩
  | keepLeft _ ha hb => exact ⟨_, family_two ha of_measure hb of_scalar⟩
  | keepRight ha _ hb => exact ⟨_, family_two ha of_scalar hb of_measure⟩
  | keepAbsolute ha => exact ⟨_, family_one ha of_measure⟩
  | keepRound _ ha => exact ⟨_, family_one ha of_measure⟩
  | keepStep _ ha hb => exact ⟨_, family_two ha of_measure hb of_measure⟩

theorem fresh_family {Γ : Scope} {op : Operator} {es : List Term} {G : Nat} {ω : Option Term}
    {T : Ty} (h : RuleType P S Γ (.fresh op es G ω) T) (ht : TakesOneFamily (.fresh op es G ω)) :
    ω = none ∧ ∃ F, Family P S Γ es F := by
  cases h with
  | looseSum _ ha hb => exact ⟨rfl, _, family_two ha of_measure hb of_measure⟩
  | looseLeft _ ha hb => exact ⟨rfl, _, family_two ha of_measure hb of_scalar⟩
  | looseRight ha _ hb => exact ⟨rfl, _, family_two ha of_scalar hb of_measure⟩
  | looseAbsolute ha => exact ⟨rfl, _, family_one ha of_measure⟩
  | looseRound _ ha => exact ⟨rfl, _, family_one ha of_measure⟩
  | looseStep _ ha hb => exact ⟨rfl, _, family_two ha of_measure hb of_measure⟩
  | fresh hop => simp [Scaling] at hop; simp [TakesOneFamily] at ht; grind
  | spanDuration => simp [TakesOneFamily] at ht
  | spanCalendar => simp [TakesOneFamily] at ht

/-- The bodies over a list that a term has as its value are typed. -/
theorem body_typed (hP : ProgramTyped P S) (hσ : RequestTyped P S σ) {Φ : Frame} {Γ : Scope}
    {t e b : Term} {T T' : Ty} {E : Base} {n : Nat} {x : Read} {ls : List Thunk} {ℓ : Thunk}
    (ht : TermTyped P S σ Φ Γ t T) (he : e ∈ t.parts) (hb : b ∈ t.parts)
    (hΓ : Γ.definition ≠ none) (hE : HasType P S Γ e (.list E n))
    (hT : HasType P S (Γ.bind E) b T') (hd : Derives P σ x.site x.analysis)
    (hs : x.site = .term Φ e) (hv : x.analysis.outcome = .value (.list ls)) (hℓ : ℓ ∈ ls) :
    TermTyped P S σ (Φ.extend ℓ) (Γ.bind E) b T' := by
  rw [hs] at hd
  have typed := sound hP hσ (typed_part ht he hE) (hv ▸ hd.evaluates)
  cases typed with
  | list _ hls => exact ⟨bind_typed ht.frame hΓ (hls ℓ hℓ), hT, native_part ht.native hb⟩

/-- The reads of a list operator that is strict in its bodies. -/
theorem collect_of (hP : ProgramTyped P S) (hσ : RequestTyped P S σ) {Φ : Frame} {Γ : Scope}
    {t e b : Term} {T : Ty} {E B : Base} {n F : Nat} {rs : List Read} {a : Analysis}
    {rest : List Thunk → Analysis → List Read → Prop}
    (ht : TermTyped P S σ Φ Γ t T) (he : e ∈ t.parts) (hb : b ∈ t.parts)
    (hΓ : Γ.definition ≠ none) (hE : HasType P S Γ e (.list E n))
    (hB : HasType P S (Γ.bind E) b (.item B)) (hF : ∀ m, B.measured = some m → m.family = F)
    (hd : ∀ r ∈ rs, Derives P σ r.site r.analysis)
    (hh : Headed (.term Φ e) (fun v b' rs' => ∃ ls, v = .list ls ∧ rest ls b' rs') a rs)
    (hrest : ∀ ls b' rs', rest ls b' rs' → ∀ r ∈ rs', r ∈ rs → Of F r ∨
      ∃ ℓ ∈ ls, r.site = .term (Φ.extend ℓ) b) : ∀ r ∈ rs, Of F r := by
  intro r hr
  rcases headed_reads hh hr with hs | ⟨v, b', rs', ⟨ls, rfl, hl⟩, hr', x, hx, hxs, hxv⟩
  · exact read_of hP hσ (hd r hr) hs (typed_part ht he hE) fun E' m h => nomatch h
  · rcases hrest ls b' rs' hl r hr' hr with hof | ⟨ℓ, hℓ, hs⟩
    · exact hof
    · exact read_of hP hσ (hd r hr) hs
        (body_typed hP hσ ht he hb hΓ hE hB (hd x hx) hxs hxv hℓ) fun E' m h h' => by
          cases h; exact hF m h'

theorem bodies_sites {Φ : Frame} {b : Term} {ls : List Thunk} {f : List Value → Option Outcome}
    {a : Analysis} {rs : List Read}
    (h : Strictly (ls.map fun ℓ => .term (Φ.extend ℓ) b) f a rs) {r : Read} (hr : r ∈ rs) :
    ∃ ℓ ∈ ls, r.site = .term (Φ.extend ℓ) b := by
  obtain ⟨ℓ, hℓ, hs⟩ := List.mem_map.mp (strictly_sites h hr)
  exact ⟨ℓ, hℓ, hs.symm⟩

/-- An owner is read as an instance. -/
theorem owner_of (hP : ProgramTyped P S) (hσ : RequestTyped P S σ) {Φ : Frame} {Γ : Scope}
    {t e : Term} {T : Ty} {ds : Finset Nat} {F : Nat} {r : Read} (ht : TermTyped P S σ Φ Γ t T)
    (he : e ∈ t.parts) (hE : HasType P S Γ e (.item (.inst ds)))
    (hd : Derives P σ r.site r.analysis) (hs : r.site = .term Φ e) : Of F r :=
  read_of hP hσ hd hs (typed_part ht he hE) fun E' m h h' => by cases h; cases h'

/-! ## Scales -/

theorem unit_mem {F u : Nat} {s : Scale} (h : P.unit F u = some s) :
    ∃ units ∈ P.families, s ∈ units := by
  simp only [Program.unit, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨units, hF, hu⟩ := h
  exact ⟨units, List.mem_of_getElem? hF, List.mem_of_getElem? hu⟩

/-- A scale term that an owner gives a unit is typed. -/
theorem scale_typed (hP : ProgramTyped P S) {F : Nat} {us : List Nat} {w : Instance}
    {x : Frame × Term} (hw : InstanceTyped P S σ w) (hx : x ∈ P.scaleTerms F us w) :
    TermTyped P S σ x.1 (.of w.definition) x.2 (.item .number) := by
  obtain ⟨u, -, hu⟩ := List.mem_filterMap.mp hx
  split at hu
  · rename_i declarers hunit
    obtain ⟨d, hfind, rfl⟩ := Option.map_eq_some_iff.mp hu
    have hd := List.mem_of_find?_eq_some hfind
    have he : d.1 = w.definition := by simpa using List.find?_some hfind
    obtain ⟨-, -, hall⟩ := hP.units F u _ hunit
    obtain ⟨-, L, -, htyped⟩ := hall d hd
    rw [← he]
    refine ⟨he ▸ frame_typed hw, htyped, fun f n as ps ho => ⟨d.2, ?_, ho⟩⟩
    obtain ⟨units, hunits, hs⟩ := unit_mem hunit
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨units, hunits, List.mem_flatMap.mpr
      ⟨_, hs, List.mem_map.mpr ⟨d, List.mem_filter.mpr ⟨hd, ?_⟩, rfl⟩⟩⟩)
    exact decide_eq_true rfl
  · cases hu

/-- An owner that declares the units of a type has the scale of each. -/
theorem has_scale {F u : Nat} {U : Finset Nat} {i : Instance} (h : Declares P F U i.definition)
    (hu : u ∈ U) : HasScale P F u (some i) := by
  rcases h.2 u hu with hl | ⟨ds, hunit, d, hd, he⟩
  · exact .inl hl
  · obtain ⟨x, hx⟩ : ∃ x, ds.find? (·.1 = i.definition) = some x :=
      Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨d, hd, decide_eq_true he⟩)
    have hx' : x.1 = i.definition := by simpa using List.find?_some hx
    exact .inr ⟨i, ds, x.2, rfl, hunit, hx' ▸ List.mem_of_find?_eq_some hx,
      by simp [Program.scaleTerms, hunit, hx]⟩

/-- A term that spells a path has no application. -/
theorem path_native {d : Option Nat} : ∀ (t : Term) {π : Path}, t.path = some π → Native P d t
  | .self, _, _, f, n, as, ps, h => by cases h with | part hs _ => cases hs
  | .parameter x, _, _, f, n, as, ps, h => by cases h with | part hs _ => cases hs
  | .result r, _, _, f, n, as, ps, h => by cases h with | part hs _ => cases hs
  | .binder k, _, _, f, n, as, ps, h => by cases h with | part hs _ => cases hs
  | .project e label, π, hπ, f, n, as, ps, h => by
    obtain ⟨π', he, -⟩ := Option.map_eq_some_iff.mp hπ
    cases h with
    | part hs ho =>
      cases List.mem_singleton.mp hs
      exact path_native e he f n as ps ho

/-! ## Requests -/

/-- A typed instance is at a site of its path. -/
theorem site_of : ∀ (i : Instance), InstanceTyped P S σ i →
    ∃ bound, InstanceSite P S i.path i.definition bound ∧ ∀ x, i.argument x = none → x ∉ bound
  | .root f, h => by
    cases h
    exact ⟨[], .root, fun _ _ => List.not_mem_nil⟩
  | .applied Φ f n as ps, h => by
    cases h with
    | applied hΦ ht hn =>
      have free : ∀ x, Instance.argument (.applied Φ f n as ps) x = none → x ∉ as.map (·.1) := by
        intro x hx hm
        obtain ⟨a, ha, he⟩ := List.mem_map.mp hm
        have hnone := Option.map_eq_none_iff.mp hx
        exact List.find?_eq_none.mp hnone a ha (decide_eq_true he)
      refine ⟨as.map (·.1), ?_, free⟩
      have ha := hn f n as ps .self
      match Φ, hΦ with
      | .root, hΦ => cases hΦ; exact .binding ha
      | .mk i ρ, hΦ =>
        cases hΦ with
        | mk hi hd _ _ =>
          rw [hd] at ha
          obtain ⟨bound, hs, -⟩ := site_of i hi
          exact .application hs ha
      | .provider i ρ, hΦ =>
        cases hΦ with
        | provider hi hd _ _ =>
          rw [hd] at ha
          obtain ⟨bound, hs, -⟩ := site_of i hi
          exact .application hs ha
  | .row i l j d, h => by
    cases h with
    | row _ hi hD hp harg hrows =>
      obtain ⟨bound, hs, hfree⟩ := site_of i hi
      exact ⟨[], .row j hs hD hp (hfree _ harg) hrows, fun _ _ => List.not_mem_nil⟩

/-- The units of an item are of the type that it has the shape of. Without a path they are
literal. -/
theorem item_units {g : GivenItem} {E : Base} (h : ItemShape P g E) : ∀ u ∈ g.units,
    ∃ m, E.measured = some m ∧ u ∈ m.units ∧
      (IsLiteralUnit P m.family u ∨ ∃ π ds, m.origin = .one π ds) := by
  induction h with
  | magnitude _ hu ho =>
    intro u hu'
    cases List.mem_singleton.mp hu'
    exact ⟨_, rfl, hu, ho⟩
  | range _ _ iha ihb =>
    intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · obtain ⟨m, hm, rest⟩ := iha u hu
      exact ⟨m, end_measured hm, rest⟩
    · obtain ⟨m, hm, rest⟩ := ihb u hu
      exact ⟨m, end_measured hm, rest⟩
  | _ => intro u hu; cases hu

theorem shape_units {g : Given} {T : Ty} (h : Shape P g T) : ∀ u ∈ g.units,
    ∃ m, T.base.measured = some m ∧ u ∈ m.units ∧
      (IsLiteralUnit P m.family u ∨ ∃ π ds, m.origin = .one π ds) := by
  cases h with
  | item hi => exact item_units hi
  | list _ _ _ hi =>
    intro u hu
    obtain ⟨x, hx, hu⟩ := List.mem_flatMap.mp hu
    exact item_units (hi x hx) u hu
  | rows => intro u hu; cases hu

theorem measure_in {Γ : Scope} {E : Base} {m : MeasureType} (h : BaseIn P Γ E)
    (hm : E.measured = some m) : MeasureIn P Γ m := by
  cases E with
  | measure m' => cases hm; exact h
  | range R =>
    cases R with
    | scalar k => cases hm
    | measure m' => cases hm; exact h
  | _ => cases hm

theorem one_declares {Γ : Scope} {m : MeasureType} {π : Path} {ds : Finset Nat}
    (h : MeasureIn P Γ m) (ho : m.origin = .one π ds) :
    ∀ d ∈ ds, Declares P m.family m.units d := by
  have hin := h.origin
  rw [ho] at hin
  exact hin.2.2

end Owners

variable {P : Program} {S : Signature} {σ : Request}

open Owners

theorem owners_known : OwnersKnown P S σ := by
  intro hP hσ Φ v u T m F w hv hm hy hw
  rcases yields_typed hP hσ (has_typed hP hσ hv) hy with h | ⟨ls, rfl⟩
  · obtain ⟨m', hm', rest⟩ := measure_known h hw
    rw [hm] at hm'
    cases hm'
    exact rest
  · cases hw

theorem keeps_owner : KeepsOwner P S σ := by
  intro hP hσ Φ Γ op es j T q F w e q' F' w' ht hev hem hev'
  cases ht.typed with
  | fits hr hw hf hw' =>
    have res := sound hP hσ ⟨ht.frame, .fits hr hw (fits_refl _) hw, ht.native⟩ hev
    cases hr with
    | keepSum _ ha hb _ ho h₁ h₂ =>
      rcases List.mem_cons.mp hem with rfl | hem'
      · exact keep_operand hP hσ ht hem ha res ho h₁ hev'
      · cases List.mem_singleton.mp hem'
        exact keep_operand hP hσ ht hem hb res ho h₂ hev'
    | keepLeft _ ha hb _ ho =>
      rcases List.mem_cons.mp hem with rfl | hem'
      · exact keep_operand hP hσ ht hem ha res ho (.inl rfl) hev'
      · cases List.mem_singleton.mp hem'
        exact (no_scalar hP hσ ht hem hb hev').elim
    | keepRight ha _ hb ho =>
      rcases List.mem_cons.mp hem with rfl | hem'
      · exact (no_scalar hP hσ ht hem ha hev').elim
      · cases List.mem_singleton.mp hem'
        exact keep_operand hP hσ ht hem hb res ho (.inl rfl) hev'
    | keepAbsolute ha ho =>
      cases List.mem_singleton.mp hem
      exact keep_operand hP hσ ht hem ha res ho (.inl rfl) hev'
    | keepRound _ ha ho =>
      cases List.mem_singleton.mp hem
      exact keep_operand hP hσ ht hem ha res ho (.inl rfl) hev'
    | keepStep _ ha hb ho h₂ =>
      rcases List.mem_cons.mp hem with rfl | hem'
      · exact keep_operand hP hσ ht hem ha res ho (.inl rfl) hev'
      · cases List.mem_singleton.mp hem'
        exact keep_operand hP hσ ht hem hb res ho h₂ hev'

theorem one_family : OneFamily P S σ := by
  intro hP hσ Φ Γ t T a rs ht htake hr
  obtain ⟨hrule, hd⟩ := hr
  cases ht.typed with
  | fits htype hw hf hw' =>
    cases t with
    | primitive op es =>
      obtain ⟨F, hF⟩ := primitive_family htype htake
      refine ⟨F, fun _ _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h), fun r hr => ?_⟩
      cases hrule with
      | primitive hs =>
        exact reads_family hP hσ ht (fun e he => he) hF (hd r hr) (terms_sites hs hr)
    | keep op es j =>
      obtain ⟨F, hF⟩ := keep_family htype
      refine ⟨F, fun _ _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h), fun r hr => ?_⟩
      cases hrule with
      | keep hs =>
        exact reads_family hP hσ ht (fun e he => he) hF (hd r hr) (terms_sites hs hr)
    | fresh op es G ω =>
      obtain ⟨rfl, F, hF⟩ := fresh_family htype htake
      refine ⟨F, fun _ _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h), fun r hr => ?_⟩
      cases hrule with
      | fresh ho =>
        rcases owned_reads ho hr with ⟨e, h, -⟩ | ⟨w, b, rs', hs, hr'⟩
        · cases h
        · exact reads_family hP hσ ht (fun e he => he) hF (hd r hr) (terms_sites hs hr')
    | magnitude e F u =>
      refine ⟨F, fun _ _ _ h => by cases h; rfl, fun _ _ _ _ h => (nomatch h), fun r hr => ?_⟩
      cases htype with
      | magnitude he hu ho _ =>
        have hmem : e ∈ (Term.magnitude e F u).parts := List.mem_singleton.mpr rfl
        cases hrule with
        | magnitude hh =>
          rcases headed_reads hh hr with hs | ⟨v, b, rs', ⟨q, F', w, rfl, hsized⟩, hr', x, hx, hxs, hxv⟩
          · exact read_of hP hσ (hd r hr) hs (typed_part ht hmem he) fun E m h h' => by
              cases h; exact of_measure m h'
          · cases hsized with
            | literals => cases hr'
            | scales hs =>
              have hdx := hd x hx
              rw [hxs] at hdx
              obtain ⟨-, -, hi⟩ :=
                measure_typed (sound_item hP hσ (typed_part ht hmem he) (hxv ▸ hdx.evaluates))
              obtain ⟨y, hy, hys⟩ := List.mem_map.mp (strictly_sites hs hr')
              exact read_of hP hσ (hd r hr) hys.symm (scale_typed hP (hi _ rfl).1 hy)
                fun E m h h' => by cases h; cases h'
    | total F ω e b =>
      refine ⟨F, fun _ _ _ h => (nomatch h), fun _ _ _ _ h => by cases h; rfl, ?_⟩
      have hmem : e ∈ (Term.total F ω e b).parts := by simp [Term.parts]
      have hmem' : b ∈ (Term.total F ω e b).parts := by simp [Term.parts]
      cases hrule with
      | total hh =>
        cases htype with
        | total hΓ he hω hb =>
          refine collect_of hP hσ ht hmem hmem' hΓ he hb of_measure hd hh
            fun ls b' rs' ho r hr' hr => ?_
          rcases owned_reads ho hr' with ⟨e', rfl, hs⟩ | ⟨w, b'', rs'', hs, hr''⟩
          · cases hω with
            | path hπ ht' =>
              exact .inl (owner_of hP hσ ht (by simp [Term.parts]) ht' (hd r hr) hs)
          · exact .inr (bodies_sites hs hr'')
        | looseTotal hΓ he hb =>
          refine collect_of hP hσ ht hmem hmem' hΓ he hb of_measure hd hh
            fun ls b' rs' ho r hr' hr => ?_
          rcases owned_reads ho hr' with ⟨e', h, hs⟩ | ⟨w, b'', rs'', hs, hr''⟩
          · cases h
          · exact .inr (bodies_sites hs hr'')
    | each op e b =>
      have hmem : e ∈ (Term.each op e b).parts := by simp [Term.parts]
      have hmem' : b ∈ (Term.each op e b).parts := by simp [Term.parts]
      cases hrule with
      | each hh =>
        cases op with
        | sort d =>
          have hrest : ∀ F ls b' rs', Each' P Φ b ls (.sort d) b' rs' → ∀ r ∈ rs', r ∈ rs → Of F r ∨
              ∃ ℓ ∈ ls, r.site = .term (Φ.extend ℓ) b := by
            intro F ls b' rs' h r hr' _
            cases h with | collect _ hs => exact .inr (bodies_sites hs hr')
          cases htype with
          | sort hΓ he hb _ =>
            exact ⟨0, fun _ _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h),
              collect_of hP hσ ht hmem hmem' hΓ he hb of_scalar hd hh (hrest 0)⟩
          | @sortMeasure _ _ _ _ _ m _ hΓ he hb =>
            exact ⟨m.family, fun _ _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h),
              collect_of hP hσ ht hmem hmem' hΓ he hb of_measure hd hh (hrest m.family)⟩
        | sum kind =>
          cases htype with
          | sum hΓ he hb =>
            refine ⟨0, fun _ _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h),
              collect_of hP hσ ht hmem hmem' hΓ he hb of_scalar hd hh ?_⟩
            intro ls b' rs' h r hr' _
            cases h with | collect _ hs => exact .inr (bodies_sites hs hr')
        | _ => exact False.elim htake
    | _ => exact False.elim htake

theorem range_family : RangeFamily P S σ := by
  intro hP hσ Φ v T a b F G w w' hv hy ha hb
  rcases yields_typed hP hσ (has_typed hP hσ hv) hy with h | ⟨ls, h⟩
  · obtain ⟨m, hm, hF, -⟩ := measure_known h (.lower ha)
    obtain ⟨m', hm', hG, -⟩ := measure_known h (.upper hb)
    rw [hm] at hm'
    cases hm'
    exact hF.trans hG.symm
  · cases h

theorem scales_found : ScalesFound P S σ := by
  intro hP hσ
  refine ⟨?_, ?_, ?_⟩
  · intro Φ Γ n F u ω w T ht ho
    cases ht.typed with
    | fits htype hw _ _ =>
      cases htype with
      | quantity _ hu hω hl _ =>
        cases ho with
        | nobody => exact .inl (hl rfl)
        | somebody he =>
          cases hω with
          | path hπ hT =>
            obtain ⟨-, hi⟩ := instance_typed
              (sound_item hP hσ (typed_part ht (List.mem_singleton.mpr rfl) hT) he)
            exact has_scale (one_declares (m := ⟨F, _, _⟩) hw rfl _ hi) hu
  · intro Φ Γ e F u q F' w T ht he
    cases ht.typed with
    | fits htype hw _ _ =>
      cases htype with
      | magnitude hT hu ho _ =>
        obtain ⟨hF, hown, hi⟩ :=
          measure_typed (sound_item hP hσ (typed_part ht (List.mem_singleton.mpr rfl) hT) he)
        refine ⟨hF, ?_⟩
        rcases ho with hl | ⟨π, ds, rfl⟩
        · exact .inl hl
        · obtain ⟨i, rfl, -, -⟩ := hown
          exact has_scale (hi i rfl).2 hu
  · intro i D x p g F ω w hi hD hp harg hg hm ho u hu
    obtain ⟨bound, hs, hfree⟩ := site_of i hi
    have hshape := hσ.shaped _ g _ hg (.mk hs hD hp (hfree x harg))
    obtain ⟨m, hmT, hum, hor⟩ := shape_units hshape u hu
    have hpar := (hP.definitions _ D hD).parameters x p hp
    by_cases hone : ∃ π ds, m.origin = .one π ds
    · obtain ⟨π, ds, hone⟩ := hone
      obtain ⟨e, he, hπ, L, -, hT⟩ := hpar.fits.owned m π ds hmT hone
      rw [he] at hm
      cases hm
      cases ho with
      | somebody hev =>
        obtain ⟨-, hw⟩ := instance_typed (sound_item hP hσ ⟨frame_typed hi, hT, path_native e hπ⟩ hev)
        exact has_scale (one_declares (measure_in hpar.wellFormed hmT) hone _ hw) hum
    · have he := hpar.fits.unowned m hmT fun π ds h => hone ⟨π, ds, h⟩
      rw [he] at hm
      cases hm
      exact .inl (hor.resolve_right hone)

end Lemma.Meaning
