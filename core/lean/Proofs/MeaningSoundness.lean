import Proofs.MeaningTypesSteps

/-! `Soundness` and `ParameterSoundness` (theorem 1).

The typing of `Specification` gives `scoped` typing, as the types of the variables of the scope of a
typed frame are well formed in it (7.13), and `scoped` typing is sound. -/

namespace Lemma.Meaning

namespace MeaningTypes

variable {P : Program} {S : Signature} {σ : Request}

/-- The types of the variables of the scope of a typed frame are well formed in it. -/
theorem binders_formed {Φ : Frame} {Γ : Scope} (h : FrameTyped P S σ Φ Γ) :
    BindersFormed P S Γ := by
  cases h with
  | root => intro k T h; simp [Scope.root] at h
  | mk => assumption
  | provider => assumption

mutual

theorem item_scoped {Φ : Frame} {v : Value} {E : Base} (h : ItemTyped P S σ Φ v E) :
    ItemT P S σ .scoped ⊤ Φ v E :=
  match h with
  | .boolean => .boolean
  | .number => .number
  | .ratio => .ratio
  | .text => .text
  | .date => .date
  | .time => .time
  | .measure ds ascending reached typed declared within owned =>
    .measure ds ascending reached (fun x hx => thunk_scoped (typed x hx)) declared within
      fun G => owned_strict (owned G)
  | .intermediate ds ascending typed owners within owned =>
    .intermediate ds ascending (fun x hx => thunk_scoped (typed x hx)) owners within
      fun G => owned_strict (owned G)
  | .range a b => .range (item_scoped a) (item_scoped b)
  | .instance i d => .instance (inst_scoped i) d
  | .row e i => .row e (inst_scoped i)
  | .index length sortable distinct typed among parts =>
    .index length sortable distinct (fun e he => inst_scoped (typed e he)) among parts
termination_by structural h

theorem value_scoped {Φ : Frame} {v : Value} {T : Ty} (h : ValueTyped P S σ Φ v T) :
    ValueT P S σ .scoped ⊤ Φ v T :=
  match h with
  | .item h => .item (item_scoped h)
  | .list length typed => .list length fun ℓ hℓ => thunk_scoped (typed ℓ hℓ)
termination_by structural h

theorem thunk_scoped {Φ : Frame} {ℓ : Thunk} {T : Ty} (h : ThunkTyped P S σ Φ ℓ T) :
    ThunkT P S σ .scoped ⊤ Φ ℓ T :=
  match h with
  | .ready h => .ready (fun e => nomatch e) (value_scoped h)
  | .term frame typed native moves =>
    .term (frame_scoped frame) typed native (moves_strict moves)
  | .veto frame => .veto (frame_scoped frame)
termination_by structural h

theorem inst_scoped {i : Instance} (h : InstanceTyped P S σ i) : InstT P S σ .scoped i :=
  match h with
  | .root => .root nofun
  | .applied frame typed native => .applied nofun (frame_scoped frame) typed native
  | .row j owner defined parameter open_ rows =>
    .row j nofun (inst_scoped owner) defined parameter open_ rows
termination_by structural h

theorem frame_scoped {Φ : Frame} {Γ : Scope} (h : FrameTyped P S σ Φ Γ) :
    FrameT P S σ .scoped ⊤ Φ Γ :=
  match h with
  | .root => .root
  | .mk instanced defined length typed formed =>
    .mk (inst_scoped instanced) defined length
      (fun k ℓ T hk hT => thunk_scoped (typed k ℓ T hk hT)) (fun e => nomatch e)
      fun _ => ⟨rfl, formed⟩
  | .provider instanced defined length typed formed =>
    .provider (inst_scoped instanced) defined length
      (fun k ℓ T hk hT => thunk_scoped (typed k ℓ T hk hT)) (fun e => nomatch e)
      fun _ => ⟨rfl, formed⟩
termination_by structural h

end

theorem site_scoped {s : Site} (h : SiteTyped P S σ s) : SiteT P S σ .scoped s := by
  cases h with
  | term h => exact .term ⟨frame_scoped h.frame, h.typed, h.native⟩
  | parameter hi hD hx => exact .parameter (inst_scoped hi) hD hx
  | «given» hi hD hx ha => exact .given (inst_scoped hi) hD hx ha

end MeaningTypes

open MeaningTypes in
/-- The outcome of a typed term has its type. -/
theorem soundness {P : Program} {S : Signature} {σ : Request} : Soundness P S σ :=
  fun hP hσ _ Γ _ T _ ht he v e =>
    value_spec (sound hP hσ he _ _ Γ T ⟨frame_scoped ht.frame, ht.typed, ht.native⟩ v e) rfl

open MeaningTypes in
/-- The outcome of a parameter has its declared type, and so has that of its request value. -/
theorem parameter_soundness {P : Program} {S : Signature} {σ : Request} :
    ParameterSoundness P S σ := by
  rintro hP hσ i x s o (rfl | rfl) hs h v e
  · exact value_spec (parameter_outcome hP hσ (site_scoped hs) h v e) rfl
  · exact value_spec (given_outcome hP hσ (site_scoped hs) h v e) rfl

end Lemma.Meaning
