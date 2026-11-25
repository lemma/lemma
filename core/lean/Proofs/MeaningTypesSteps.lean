import Proofs.MeaningTypes

/-! Soundness of the types (`CORE.md` 4, 6 and 12, theorem 1), by induction on the rules of the meaning,
and the sites that an evaluation reaches. -/

namespace Lemma.Meaning

namespace MeaningTypes

variable {P : Program} {S : Signature} {σ : Request}

/-! ## Measures of owners -/

theorem path_sizes {Φ : Frame} {Γ : Scope} {m : MeasureType} {π : Path} {ds : Finset Nat} {e : Term}
    {w : Instance} (hw : MeasureIn P Γ m) (ho : m.origin = .one π ds) (hπ : e.path = some π)
    (he : Evaluates P σ Φ e (.value (.instance w))) (ht : InstanceTyped P S σ w)
    (hd : w.definition ∈ ds) : Sizes P S σ Φ m (some w) := by
  refine ⟨fun i h => ?_, fun i h => ?_, ?_⟩
  · cases h
    exact ht
  · cases h
    have := hw.origin
    rw [ho] at this
    exact this.2.2 _ hd
  · rw [ho]
    refine ⟨w, rfl, hd, ?_⟩
    unfold Denotes
    rwa [← path_spells hπ]

/-- What an owner term has, when it is typed. -/
def OwnsTyped (P : Program) (S : Signature) (σ : Request) (Φ : Frame) (ω : Option Term)
    (x : Owner) : Prop :=
  ∀ e w, ω = some e → x = .of (some w) → ∀ Γ ds, TermTyped P S σ Φ Γ e (.item (.inst ds)) →
    InstanceTyped P S σ w ∧ w.definition ∈ ds

theorem owns_evaluates {Φ : Frame} {ω : Option Term} {w : Option Instance}
    (h : Owns P σ Φ ω (.of w)) : (ω = none ∧ w = none) ∨
      ∃ e i, ω = some e ∧ w = some i ∧ Evaluates P σ Φ e (.value (.instance i)) := by
  cases h with
  | nobody => exact .inl ⟨rfl, rfl⟩
  | somebody he => exact .inr ⟨_, _, rfl, rfl, he⟩

/-- Without an owner there is no value. -/
theorem owns_without {Φ : Frame} {ω : Option Term} {o : Outcome} (h : Owns P σ Φ ω (.without o)) :
    o.NoValue := by
  cases h with
  | unknown _ hn => exact hn

theorem owns_sizes {Φ : Frame} {Γ : Scope} {m : MeasureType} {ω : Option Term} {w : Option Instance}
    (hf : FrameTyped P S σ Φ Γ) (hω : OriginOf P S Γ ω m.origin) (hm : MeasureIn P Γ m)
    (ho : Owns P σ Φ ω (.of w)) (ih : OwnsTyped P S σ Φ ω (.of w)) : Sizes P S σ Φ m w := by
  cases hO : m.origin with
  | none =>
    rw [hO] at hω
    cases hω
    cases ho
    exact sizes_none fun π ds e => by cases hO.symm.trans e
  | several => rw [hO] at hω; cases hω
  | one π ds =>
    rw [hO] at hω
    cases hω with
    | path hπ ht =>
      cases ho with
      | somebody he =>
        obtain ⟨h1, h2⟩ := ih _ _ rfl rfl Γ ds ⟨hf, ht, native_path hπ⟩
        exact path_sizes hm hO hπ he h1 h2

theorem scaled_value {F : Nat} {w : Option Instance} {us : List Nat}
    {f : (Nat → ℚ) → Option Outcome} {v : Value} (h : Scaled P σ F w us f (.value v)) :
    ∃ scale, f scale = some (.value v) := by
  cases h with
  | literals h => exact ⟨_, h⟩
  | scales _ hs => cases hs with | value h => exact ⟨_, h⟩

theorem strict_value {f : List Value → Option Outcome} {os : List Outcome} {v : Value}
    (h : Strict f os (.value v)) : ∃ vs : List Value, os = vs.map .value ∧ f vs = some (.value v) := by
  cases h with | value h => exact ⟨_, rfl, h⟩

theorem sized_value {F : Nat} {us : List Nat} {f : (Nat → ℚ) → Option Outcome}
    {w : Option Instance} {v : Value} {rs : List Read} (h : Sized P F us f w (.value v) rs) :
    ∃ scale, f scale = some (.value v) := by
  cases h with
  | literals h => exact ⟨_, h⟩
  | scales h =>
    cases h with
    | mk _ hs =>
      obtain ⟨vs, -, e⟩ := strict_value hs
      exact ⟨_, e⟩

theorem gives_measures (hP : ProgramTyped P S) (hσ : RequestTyped P S σ) {i : Instance}
    {D : Definition} {x : Nat} {p : Parameter} {offset : Int} {g : Given} {F : Nat} {ω : Option Term}
    {w : Option Instance} {us : List Nat} {o : Outcome} (hi : InstanceTyped P S σ i)
    (hD : P.definitionOf i = some D) (hp : D.parameters[x]? = some p) (ha : i.argument x = none)
    (hg : σ (i.path ++ [.label p.label]) = some g) (hgi : g.Items) (hm : p.measure = some (F, ω))
    (ho : Owns P σ i.frame ω (.of w)) (ih : OwnsTyped P S σ i.frame ω (.of w))
    (h : Scaled P σ F w us (fun scale => givenOut offset F w scale g) o) :
    OutcomeTyped P S σ i.frame o (S.parameter i.definition x) := by
  intro v e
  subst e
  obtain ⟨scale, hs⟩ := scaled_value h
  obtain ⟨m, hT, hF, hω⟩ := owner_typed hP hi hD hp hm
  refine given_typed (shaped hσ hg (constrained hi hD hp ha) ?_) (fun m' hm' => ?_) hs
  · rintro rfl
    exact hgi
  cases hT.symm.trans hm'
  refine ⟨hF, ?_⟩
  have hw := ((hP.definitions _ D hD).parameters x p hp).wellFormed
  rcases hω with ⟨rfl, hn⟩ | ⟨e, π, ds, rfl, hO, hπ, ht⟩
  · cases ho
    exact sizes_none hn
  · cases ho with
    | somebody he =>
      obtain ⟨h1, h2⟩ := ih _ _ rfl rfl _ _ ht
      exact path_sizes (measured_in hw hT) hO hπ he h1 h2

theorem gives_rows (hP : ProgramTyped P S) (hσ : RequestTyped P S σ) {i : Instance}
    {D : Definition} {x : Nat} {p : Parameter} {n d : Nat} (hi : InstanceTyped P S σ i)
    (hD : P.definitionOf i = some D) (hp : D.parameters[x]? = some p) (ha : i.argument x = none)
    (hg : σ (i.path ++ [.label p.label]) = some (.rows n)) (hd : p.rows = some d) :
    ValueTyped P S σ i.frame (.list (i.rows p.label d n)) (S.parameter i.definition x) := by
  have hf := ((hP.definitions _ D hD).parameters x p hp).fits
  have hr := (hf.rows d).mp hd
  have hs := shaped hσ hg (constrained hi hD hp ha) (by simp)
  have hrow : ∀ j, InstanceTyped P S σ (.row i p.label j d) := fun j => .row j hi hD hp ha hr
  rcases rows_cases hr with ⟨N, e⟩ | ⟨N, e⟩
  · rw [e] at hs ⊢
    cases hs with
    | rows _ hn =>
      refine .list (by simpa [Instance.rows] using hn) fun ℓ hℓ => ?_
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hℓ
      exact .ready (.item (.instance (hrow _) (by simp [Instance.definition])))
  · rw [e] at hs ⊢
    cases hs with
    | rows _ hn =>
      refine .list (by simpa [Instance.rows] using hn) fun ℓ hℓ => ?_
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hℓ
      exact .ready (.item (.row rfl (hrow _)))

/-- A default in the scope of its definition. -/
theorem default_typed (hP : ProgramTyped P S) {i : Instance} {D : Definition} {x : Nat}
    {p : Parameter} {t : Term} (hi : InstanceTyped P S σ i) (hD : P.definitionOf i = some D)
    (hp : D.parameters[x]? = some p) (ht : p.default = some t) :
    TermTyped P S σ i.frame (.of i.definition) t (S.parameter i.definition x) := by
  obtain ⟨L, -, h⟩ := ((hP.definitions _ D hD).parameters x p hp).default t ht
  exact ⟨frame_of hi rfl rfl, h, native_term (terms_default hD hp ht)⟩

theorem gives_none (hP : ProgramTyped P S) {i : Instance} {D : Definition} {x : Nat} {p : Parameter}
    (hD : P.definitionOf i = some D) (hp : D.parameters[x]? = some p) (hl : p.list = true) :
    ValueTyped P S σ i.frame (.list []) (S.parameter i.definition x) := by
  obtain ⟨E, n, e⟩ := ((hP.definitions _ D hD).parameters x p hp).fits.list.mp hl
  rw [e]
  exact .list (Nat.zero_le _) fun ℓ hℓ => by cases hℓ

/-! ## Values of operands -/

/-- Values that terms in a frame have, of their types. -/
def Vals (P : Program) (S : Signature) (σ : Request) (Φ : Frame) (es : List Term)
    (vs : List Value) : Prop :=
  List.Forall₂ (fun e v => ∀ Γ T, TermTyped P S σ Φ Γ e T → ValueTyped P S σ Φ v T) es vs

theorem vals_two {Φ : Frame} {a b : Term} {vs : List Value} (h : Vals P S σ Φ [a, b] vs) :
    ∃ u u', vs = [u, u'] ∧ (∀ Γ T, TermTyped P S σ Φ Γ a T → ValueTyped P S σ Φ u T) ∧
      ∀ Γ T, TermTyped P S σ Φ Γ b T → ValueTyped P S σ Φ u' T := by
  cases h with | cons h h' => cases h' with | cons h' h'' => cases h''; exact ⟨_, _, rfl, h, h'⟩

theorem vals_one {Φ : Frame} {a : Term} {vs : List Value} (h : Vals P S σ Φ [a] vs) :
    ∃ u, vs = [u] ∧ ∀ Γ T, TermTyped P S σ Φ Γ a T → ValueTyped P S σ Φ u T := by
  cases h with | cons h h' => cases h'; exact ⟨_, rfl, h⟩

theorem item_of {Φ : Frame} {v : Value} {E : Base} (h : ValueTyped P S σ Φ v (.item E)) :
    ItemTyped P S σ Φ v E := by
  cases h with | item h => exact h

theorem index_of {Φ : Frame} {v : Value} {ds : Finset Nat} {parts : List KeyPart} {n : Nat}
    (h : ItemTyped P S σ Φ v (.index ds parts n)) : ∃ es, v = .index es := by
  cases h with | index => exact ⟨_, rfl⟩

theorem list_of {Φ : Frame} {v : Value} {E : Base} {n : Nat} (h : ValueTyped P S σ Φ v (.list E n)) :
    ∃ ls, v = .list ls ∧ ls.length ≤ n ∧ ∀ ℓ ∈ ls, ThunkTyped P S σ Φ ℓ (.item E) := by
  cases h with | list hl ht => exact ⟨_, rfl, hl, ht⟩

theorem vals_items {Φ : Frame} {Γ : Scope} (hf : FrameTyped P S σ Φ Γ) : ∀ {es : List Term}
    {Es : List Base} {vs : List Value}, HasTypes P S Γ es Es → Vals P S σ Φ es vs →
      (∀ e ∈ es, Native P Γ.definition e) → List.Forall₂ (ItemTyped P S σ Φ) vs Es
  | [], _, _, ht, hv, _ => by cases ht; cases hv; exact .nil
  | e :: es, _, _, ht, hv, hn => by
    cases ht with
    | cons h ht =>
      cases hv with
      | cons hu hv =>
        exact .cons (item_of (hu _ _ ⟨hf, h, hn e List.mem_cons_self⟩))
          (vals_items hf ht hv fun x hx => hn x (List.mem_cons_of_mem _ hx))

theorem types_in {Γ : Scope} : ∀ {es : List Term} {Es : List Base}, HasTypes P S Γ es Es →
    ∀ E ∈ Es, BaseIn P Γ E
  | [], _, ht, E, hE => by cases ht; cases hE
  | _ :: es, _, ht, E, hE => by
    cases ht with
    | cons h ht =>
      rcases List.mem_cons.mp hE with rfl | hE
      · exact wellFormed h
      · exact types_in ht E hE

/-- A primitive has a value of its type. -/
theorem primitive_typed {Φ : Frame} {Γ : Scope} {δ : Precision} {op : Operator} {es : List Term}
    {T : Ty} {vs : List Value} {v : Value} (hf : FrameTyped P S σ Φ Γ)
    (hr : RuleType P S Γ (.primitive op es) T) (hn : ∀ e ∈ es, Native P Γ.definition e)
    (hv : Vals P S σ Φ es vs) (h : applied δ op vs = some (.value v)) : ValueTyped P S σ Φ v T := by
  cases hr with
  | plain _ hts ht =>
    exact .item (applied_table ((table_plain ht).symm ▸ ht) (vals_items hf hts hv hn) h)
  | comparison hc => exact .item (boolean_item (deciding_applied (.inl hc) h))
  | scaling _ hts _ ht => exact .item (applied_table ht (vals_items hf hts hv hn) h)
  | shiftDuration ha hb =>
    obtain ⟨u, u', rfl, hu, hu'⟩ := two_values (vals_items hf (.cons ha (.cons hb .nil)) hv hn)
    obtain ⟨q, w, rfl, -⟩ := item_sizes hu'
    cases hu
    exact .item (shiftDuration_item (Option.some.inj h))
  | shiftCalendar ha hb =>
    obtain ⟨u, u', rfl, hu, hu'⟩ := two_values (vals_items hf (.cons ha (.cons hb .nil)) hv hn)
    obtain ⟨q, w, rfl, -⟩ := item_sizes hu'
    cases hu
    exact .item (shiftCalendar_item (Option.some.inj h))
  | range ha hb =>
    obtain ⟨u, u', rfl, hu, hu'⟩ := two_values (vals_items hf (.cons ha (.cons hb .nil)) hv hn)
    exact .item (ranged_item hu hu' (Option.some.inj h))
  | lower ha =>
    obtain ⟨u, rfl, hu⟩ := one_value (vals_items hf (.cons ha .nil) hv hn)
    cases hu with
    | range hl hu' =>
      rw [← Outcome.value.inj (Option.some.inj h)]
      exact .item hl
  | upper ha =>
    obtain ⟨u, rfl, hu⟩ := one_value (vals_items hf (.cons ha .nil) hv hn)
    cases hu with
    | range hl hu' =>
      rw [← Outcome.value.inj (Option.some.inj h)]
      exact .item hu'
  | member => exact .item (boolean_item (deciding_applied (.inr rfl) h))
  | memberMeasure => exact .item (boolean_item (deciding_applied (.inr rfl) h))
  | append ha hb =>
    obtain ⟨u, u', rfl, hu, hu'⟩ := vals_two hv
    obtain ⟨ls, rfl, hl, ht⟩ := list_of (hu _ _ ⟨hf, ha, hn _ (by simp)⟩)
    obtain ⟨ls', rfl, hl', ht'⟩ := list_of (hu' _ _ ⟨hf, hb, hn _ (by simp)⟩)
    rw [← Outcome.value.inj (Option.some.inj h)]
    refine .list (by rw [List.length_append]; omega) fun ℓ hℓ => ?_
    rcases List.mem_append.mp hℓ with hℓ | hℓ
    · exact ht ℓ hℓ
    · exact ht' ℓ hℓ
  | top ha hb =>
    obtain ⟨u, u', rfl, hu, hu'⟩ := vals_two hv
    have hu := hu _ _ ⟨hf, ha, hn _ (by simp)⟩
    obtain ⟨ls, rfl, hl, ht⟩ := list_of hu
    have hu' := item_of (hu' _ _ ⟨hf, hb, hn _ (by simp)⟩)
    cases hu'
    obtain ⟨ls', rfl, h1, h2⟩ := first_sub (Option.some.inj h)
    exact list_sub hu h1 h2
  | entry he hts hk =>
    cases hv with
    | cons hu hv =>
      obtain ⟨i, rfl, hi, hd⟩ := instance_of (item_of (hu _ _ ⟨hf, he, hn _ (by simp)⟩))
      change apply δ .entry (.instance i :: _) = _ at h
      rw [apply_entry] at h
      obtain ⟨key, hkey, ho⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨h1, h2⟩ := key_is hk (types_in hts)
        (vals_items hf hts hv fun x hx => hn x (List.mem_cons_of_mem _ hx)) hkey
      exact .item (entry_item hi hd h1 h2 ho)
  | lookup he hts hk =>
    cases hv with
    | cons hu hv =>
      have hu := item_of (hu _ _ ⟨hf, he, hn _ (by simp)⟩)
      obtain ⟨es', rfl⟩ := index_of hu
      change apply δ .lookup (.index es' :: _) = _ at h
      rw [apply_lookup] at h
      obtain ⟨key, hkey, ho⟩ := Option.map_eq_some_iff.mp h
      exact .item (lookup_item hu ho)

theorem keep_typed {Φ : Frame} {Γ : Scope} {δ : Precision} {op : Operator} {es : List Term} {j : Nat}
    {T : Ty} {vs : List Value} {v : Value} (hf : FrameTyped P S σ Φ Γ)
    (hr : RuleType P S Γ (.keep op es j) T) (hn : ∀ e ∈ es, Native P Γ.definition e)
    (hv : Vals P S σ Φ es vs) (h : kept' δ op j vs = some (.value v)) : ValueTyped P S σ Φ v T := by
  obtain ⟨q, q', F', w, hj, rfl, -⟩ := kept_value h
  -- The operand is a measure of the type of the result.
  have key : ∀ {m : MeasureType}, ItemTyped P S σ Φ (.measure q F' w) (.measure m) →
      ValueTyped P S σ Φ (.measure q' F' w) (.item (.measure m)) := by
    intro m hm
    obtain ⟨_, _, e, hz⟩ := item_sizes hm
    cases e
    exact .item (sizes_item hz)
  cases hr with
  | keepSum _ ha hb hjo =>
    obtain ⟨u, u', rfl, hu, hu'⟩ := two_values (vals_items hf (.cons ha (.cons hb .nil)) hv hn)
    rcases hjo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases hj; exact key hu
    · cases hj; exact key hu'
  | keepLeft _ ha hb =>
    obtain ⟨u, u', rfl, hu, hu'⟩ := two_values (vals_items hf (.cons ha (.cons hb .nil)) hv hn)
    cases hj; exact key hu
  | keepRight ha _ hb =>
    obtain ⟨u, u', rfl, hu, hu'⟩ := two_values (vals_items hf (.cons ha (.cons hb .nil)) hv hn)
    cases hj; exact key hu'
  | keepAbsolute ha =>
    obtain ⟨u, rfl, hu⟩ := one_value (vals_items hf (.cons ha .nil) hv hn)
    cases hj; exact key hu
  | keepRound _ ha =>
    obtain ⟨u, rfl, hu⟩ := one_value (vals_items hf (.cons ha .nil) hv hn)
    cases hj; exact key hu
  | keepStep _ ha hb =>
    obtain ⟨u, u', rfl, hu, hu'⟩ := two_values (vals_items hf (.cons ha (.cons hb .nil)) hv hn)
    cases hj; exact key hu

/-- A measure of no owner, of several origins. -/
theorem loose_typed {Φ : Frame} {q : ℚ} {F : Nat} {U : Finset Nat} :
    ValueTyped P S σ Φ (.measure q F none) (.item (.measure ⟨F, U, .several⟩)) :=
  .item (sizes_item (m := ⟨F, U, .several⟩) (sizes_none fun _ _ e => by cases e))

theorem fresh_typed {Φ : Frame} {Γ : Scope} {op : Operator} {es : List Term} {F : Nat}
    {ω : Option Term} {T : Ty} {w : Option Instance} {q : ℚ} (hf : FrameTyped P S σ Φ Γ)
    (hr : RuleType P S Γ (.fresh op es F ω) T) (hw : WellFormed P Γ T)
    (ho : Owns P σ Φ ω (.of w)) (ih : OwnsTyped P S σ Φ ω (.of w)) :
    ValueTyped P S σ Φ (.measure q F w) T := by
  cases hr with
  | looseSum => cases ho; exact loose_typed
  | looseLeft => cases ho; exact loose_typed
  | looseRight => cases ho; exact loose_typed
  | looseAbsolute => cases ho; exact loose_typed
  | looseRound => cases ho; exact loose_typed
  | looseStep => cases ho; exact loose_typed
  | @fresh _ _ _ _ _ U _ o _ _ _ hω =>
    exact .item (sizes_item (m := ⟨F, U, o⟩) (owns_sizes hf hω hw ho ih))
  | @spanDuration _ _ _ U _ o _ _ hω =>
    exact .item (sizes_item (m := ⟨F, U, o⟩) (owns_sizes hf hω hw ho ih))
  | @spanCalendar _ _ _ U _ o _ _ hω =>
    exact .item (sizes_item (m := ⟨F, U, o⟩) (owns_sizes hf hω hw ho ih))

theorem total_typed {Φ : Frame} {Γ : Scope} {e b : Term} {F : Nat}
    {ω : Option Term} {T : Ty} {w : Option Instance} {q : ℚ} (hf : FrameTyped P S σ Φ Γ)
    (hr : RuleType P S Γ (.total F ω e b) T) (hw : WellFormed P Γ T)
    (ho : Owns P σ Φ ω (.of w)) (ih : OwnsTyped P S σ Φ ω (.of w)) :
    ValueTyped P S σ Φ (.measure q F w) T := by
  cases hr with
  | looseTotal => cases ho; exact loose_typed
  | @total _ _ _ _ _ E n U o _ _ hω _ =>
    exact .item (sizes_item (m := ⟨F, U, o⟩) (owns_sizes hf hω hw ho ih))

/-- The bodies of a list operator have values of their type, each in the frame of its element. -/
theorem body_items {Φ : Frame} {Γ : Scope} {ls : List Thunk} {b : Term} {E E' : Base}
    {vs : List Value} (hf : FrameTyped P S σ Φ Γ) (hd : Γ.definition ≠ none)
    (hl : ∀ ℓ ∈ ls, ThunkTyped P S σ Φ ℓ (.item E)) (hb : HasType P S (Γ.bind E) b (.item E'))
    (hn : Native P Γ.definition b)
    (hv : List.Forall₂ (fun (x : Frame × Term) v => ∀ Γ T, TermTyped P S σ x.1 Γ x.2 T →
      ValueTyped P S σ x.1 v T) (ls.map fun ℓ => (Φ.extend ℓ, b)) vs) :
    vs.length = ls.length ∧ ∀ u ∈ vs, ∃ Φ', ItemTyped P S σ Φ' u E' := by
  rw [List.forall₂_map_left_iff] at hv
  refine ⟨hv.length_eq.symm, ?_⟩
  induction hv with
  | nil => intro u hu; cases hu
  | cons h _ ih =>
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact ⟨_, item_of (h _ _ ⟨frame_extend hf hd (hl _ List.mem_cons_self), hb, hn⟩)⟩
    · exact ih (fun ℓ hℓ => hl ℓ (List.mem_cons_of_mem _ hℓ)) u hu

theorem collect_typed {Φ : Frame} {Γ : Scope} {δ : Precision} {op : ListOperator} {e b : Term}
    {T : Ty} {ls : List Thunk} {vs : List Value} {v : Value} (hf : FrameTyped P S σ Φ Γ)
    (hr : RuleType P S Γ (.each op e b) T) (hn : Native P Γ.definition (.each op e b))
    (ho : op = .filter ∨ (∃ d, op = .sort d) ∨ (∃ k, op = .sum k) ∨
      (∃ k, op = .product k) ∨ op = .unique ∨ op = .index)
    (hl : ∀ Γ T, TermTyped P S σ Φ Γ e T → ValueTyped P S σ Φ (.list ls) T)
    (hv : List.Forall₂ (fun (x : Frame × Term) v => ∀ Γ T, TermTyped P S σ x.1 Γ x.2 T →
      ValueTyped P S σ x.1 v T) (ls.map fun ℓ => (Φ.extend ℓ, b)) vs)
    (h : collect δ op ls vs = some (.value v)) : ValueTyped P S σ Φ v T := by
  have hne : Native P Γ.definition e := native_part hn (by simp [Term.parts])
  have hnb : Native P Γ.definition b := native_part hn (by simp [Term.parts])
  cases hr with
  | map => simp at ho
  | quantifier => simp at ho
  | find => simp at ho
  | filter hd he hb =>
    have hT := hl _ _ ⟨hf, he, hne⟩
    rw [← Outcome.value.inj (Option.some.inj h)]
    exact list_sub hT (kept_sub vs ls).1 (kept_sub vs ls).2
  | sort hd he hb =>
    obtain ⟨ls', rfl, h1, h2⟩ := sorted_sub (Option.some.inj h)
    exact list_sub (hl _ _ ⟨hf, he, hne⟩) h1 h2
  | sortMeasure hd he hb =>
    obtain ⟨ls', rfl, h1, h2⟩ := sorted_sub (Option.some.inj h)
    exact list_sub (hl _ _ ⟨hf, he, hne⟩) h1 h2
  | sum hd he hb =>
    cases hl _ _ ⟨hf, he, hne⟩ with
    | list _ ht =>
      obtain ⟨-, hu⟩ := body_items hf hd ht hb hnb hv
      refine .item (sum_item (fun u m => ?_) h)
      obtain ⟨Φ', hu⟩ := hu u m
      exact item_moves hu .scalar
  | product hd he hb =>
    cases hl _ _ ⟨hf, he, hne⟩ with
    | list _ ht =>
      obtain ⟨-, hu⟩ := body_items hf hd ht hb hnb hv
      simp only [collect] at h
      split at h
      · cases h
      · refine .item (product_item (fun u m => ?_) h)
        obtain ⟨Φ', hu⟩ := hu u m
        exact item_moves hu .scalar
  | unique => exact .item (unique_item (Option.some.inj h))
  | index hd he hb =>
    cases hl _ _ ⟨hf, he, hne⟩ with
    | list hn ht =>
      obtain ⟨hlen, hu⟩ := body_items hf hd ht hb hnb hv
      refine .item (index_item (Φ := Φ) (fun u m => ?_) (hlen.trans_le hn) (Option.some.inj h))
      obtain ⟨Φ', hu⟩ := hu u m
      exact item_moves hu (.index (Finset.Subset.refl _))

/-- The elements of a map. -/
theorem map_typed {Φ : Frame} {Γ : Scope} {ls : List Thunk} {b : Term} {E E' : Base} {n : Nat}
    (hf : FrameTyped P S σ Φ Γ) (hd : Γ.definition ≠ none)
    (hl : ValueTyped P S σ Φ (.list ls) (.list E n))
    (hb : HasType P S (Γ.bind E) b (.item E')) (hn : Native P Γ.definition b) :
    ValueTyped P S σ Φ (.list (ls.map fun ℓ => .term (Φ.extend ℓ) b))
      (.list (E'.mapOrigin (Origin.escape Γ.binders.length)) n) := by
  cases hl with
  | list hlen ht =>
    refine .list (by simpa using hlen) fun ℓ' hℓ' => ?_
    obtain ⟨ℓ, hℓ, rfl⟩ := List.mem_map.mp hℓ'
    refine .term (frame_extend hf hd (ht ℓ hℓ)) hb hn (.item ?_)
    have horigin : ∀ m, MeasureIn P (Γ.bind E) m → MeasureMoves P σ (Φ.extend ℓ) Φ m
        { m with origin := m.origin.escape Γ.binders.length } := by
      intro m hm
      refine ⟨rfl, Finset.Subset.refl _, ?_⟩
      have ho := hm.origin
      change OriginMoves P σ (Φ.extend ℓ) Φ m.origin (m.origin.escape Γ.binders.length)
      cases hO : m.origin with
      | none => exact .none
      | several => exact .several
      | one π ds =>
        rw [hO] at ho
        unfold Origin.escape
        simp only
        split
        · exact .several
        · rename_i hk
          refine .one (Finset.Subset.refl _) fun i hi => ?_
          refine denotes_like (extend_inst Φ ℓ) (fun k hr ℓ' hk' => ?_) hi
          have hin := ho.1
          rw [hr] at hin hk
          simp only [RootIn, Scope.bind, List.length_append, List.length_singleton] at hin
          have hne : k ≠ Γ.binders.length := fun e => hk (by rw [e])
          exact extend_bound' Φ ℓ (by rw [frame_bound hf]; omega) hk'
    have hw := wellFormed hb
    cases E' with
    | boolean => exact .boolean
    | scalar => exact .scalar
    | measure m => exact .measure (horigin m hw)
    | range R =>
      cases R with
      | scalar => exact .rangeScalar
      | measure m => exact .rangeMeasure (horigin m hw)
    | inst => exact .inst (Finset.Subset.refl _)
    | row => exact .row (extend_inst Φ ℓ)
    | index => exact .index (Finset.Subset.refl _)

/-! ## Soundness -/

theorem junction_boolean {β : Bool} {os : List Outcome} {v : Value}
    (h : Junction β os (.value v)) : ∃ b, v = .boolean b := by
  cases h with
  | absorbed => exact ⟨_, rfl⟩
  | all => exact ⟨_, rfl⟩

theorem refines_value {i : Instance} {f : Nat → Outcome} {cs : List Predicate} {o : Outcome} {v : Value}
    (h : Refines P σ i f cs o (.value v)) : o = .value v := by
  cases h with
  | without _ => rfl
  | value _ hs =>
    obtain ⟨vs, -, e⟩ := strict_value hs
    exact Option.some.inj e

theorem of_rule {Φ : Frame} {t : Term} {o : Outcome} (h : ∀ Γ T v, o = .value v →
    FrameTyped P S σ Φ Γ → RuleType P S Γ t T → WellFormed P Γ T → Native P Γ.definition t →
      ValueTyped P S σ Φ v T) : Agrees P S σ Φ t o := by
  intro Γ T ht v e
  cases ht.typed with
  | fits hr hw hf hw' => exact value_fits (h Γ _ v e ht.frame hr hw ht.native) hf (grounded hw')

/-- The walks of terms give values of their types. -/
def WalksTyped (P : Program) (S : Signature) (σ : Request) (es : List (Frame × Term))
    (os : List Outcome) : Prop :=
  ∀ vs : List Value, os = vs.map .value →
    List.Forall₂ (fun (x : Frame × Term) v => ∀ Γ T, TermTyped P S σ x.1 Γ x.2 T →
      ValueTyped P S σ x.1 v T) es vs

theorem walks_vals {Φ : Frame} {es : List Term} {os : List Outcome} {vs : List Value}
    (h : WalksTyped P S σ (es.map fun e => (Φ, e)) os) (e : os = vs.map .value) :
    Vals P S σ Φ es vs := by
  have := h vs e
  rwa [List.forall₂_map_left_iff] at this

/-- A typed thunk has an outcome of its type. -/
def ForcesTyped (P : Program) (S : Signature) (σ : Request) (ℓ : Thunk) (o : Outcome) : Prop :=
  ∀ Φ T, ThunkTyped P S σ Φ ℓ T → OutcomeTyped P S σ Φ o T

/-- What is found among typed elements has their type. -/
def FindsTyped (P : Program) (S : Signature) (σ : Request) (es : List (Frame × Term × Thunk))
    (o : Outcome) : Prop :=
  ∀ Φ T, (∀ x ∈ es, ThunkTyped P S σ Φ x.2.2 T) → OutcomeTyped P S σ Φ o T

/-- What gives a parameter its outcome has the type of the parameter. -/
def GivesTyped (P : Program) (S : Signature) (σ : Request) (i : Instance) (x : Nat) (p : Parameter)
    (o : Outcome) : Prop :=
  ∀ D, InstanceTyped P S σ i → P.definitionOf i = some D → D.parameters[x]? = some p →
    OutcomeTyped P S σ i.frame o (S.parameter i.definition x)

/-- What is chosen of typed terms has their type. -/
def ChoosesTyped (P : Program) (S : Signature) (σ : Request) (Φ : Frame) (bs : List (Term × Term))
    (d : Term) (o : Outcome) : Prop :=
  ∀ Γ T, TermTyped P S σ Φ Γ d T → (∀ b ∈ bs, TermTyped P S σ Φ Γ b.2 T) →
    OutcomeTyped P S σ Φ o T

/-- The outcome of a typed term has its type. -/
theorem sound (hP : ProgramTyped P S) (hσ : RequestTyped P S σ) {Φ : Frame} {t : Term} {o : Outcome}
    (h : Evaluates P σ Φ t o) : Agrees P S σ Φ t o := by
  apply @Evaluates.rec P σ
    (fun Φ t o _ => Agrees P S σ Φ t o)
    (fun Φ ω x _ => OwnsTyped P S σ Φ ω x)
    (fun _ _ _ _ _ _ => True)
    (fun ℓ o _ => ForcesTyped P S σ ℓ o)
    (fun es o _ => FindsTyped P S σ es o)
    (fun i x p _ o _ => GivesTyped P S σ i x p o)
    (fun _ _ _ _ _ _ => True)
    (fun _ _ _ _ _ _ => True)
    (fun es os _ => WalksTyped P S σ es os)
    (fun _ _ _ _ => True)
    (fun Φ bs d o _ => ChoosesTyped P S σ Φ bs d o)
  case t => exact h
  case boolean =>
    intros
    refine of_rule fun Γ T v e hf hr hw hn => ?_
    cases e; cases hr; exact .item .boolean
  case number =>
    intros
    refine of_rule fun Γ T v e hf hr hw hn => ?_
    cases e; cases hr; exact .item .number
  case ratio =>
    intros
    refine of_rule fun Γ T v e hf hr hw hn => ?_
    cases e; cases hr; exact .item .ratio
  case text =>
    intros
    refine of_rule fun Γ T v e hf hr hw hn => ?_
    cases e; cases hr; exact .item .text
  case date =>
    intros
    refine of_rule fun Γ T v e hf hr hw hn => ?_
    cases e; cases hr; exact .item .date
  case time =>
    intros
    refine of_rule fun Γ T v e hf hr hw hn => ?_
    cases e; cases hr; exact .item .time
  case «instant» =>
    intros
    refine of_rule fun Γ T v e hf hr hw hn => ?_
    cases e; cases hr; exact .item .date
  case binder =>
    intros
    rename_i hk _ ih
    refine of_rule fun Γ T v e hf hr hw hn => ?_
    cases hr with | binder hT _ => exact ih _ _ (frame_binder hf hk hT) v e
  case parameter =>
    intros
    rename_i hi hD hp _ hR ih _
    refine of_rule fun Γ T v e hf hr hw hn => ?_
    subst e
    obtain ⟨ht, hd⟩ := frame_inst' hf hi
    cases hr with
    | parameter hd' _ _ _ =>
      cases hd.symm.trans hd'
      have := ih _ ht hD hp v (refines_value hR)
      exact value_moves this
        (moves_inst ((hP.definitions _ _ hD).parameters _ _ hp).wellFormed hi.symm)
  case result =>
    intros
    rename_i hi hD hq _ ih
    refine of_rule fun Γ T v e hf hr hw hn => ?_
    obtain ⟨ht, hd⟩ := frame_inst' hf hi
    cases hr with
    | result hd' _ _ _ =>
      cases hd.symm.trans hd'
      obtain ⟨hwf, hT⟩ := body_typed hP ht hD hq
      exact value_moves (ih _ _ hT v e) (moves_inst hwf hi.symm)
  case primitive =>
    intros
    rename_i hs ih
    refine of_rule fun Γ T v e hf hr hw hn => ?_
    subst e
    obtain ⟨vs, hvs, hv⟩ := strict_value hs
    exact primitive_typed hf hr (fun e he => native_part hn he) (walks_vals ih hvs) hv
  case junction =>
    intros
    rename_i hj _
    refine of_rule fun Γ T v e hf hr hw hn => ?_
    subst e
    cases hr with | junction => exact .item (boolean_item (junction_boolean hj))
  case choose =>
    intros
    rename_i ih
    refine of_rule fun Γ T v e hf hr hw hn => ?_
    cases hr with
    | choose hd _ hb =>
      refine ih Γ T ⟨hf, hd, native_part hn (by simp [Term.parts])⟩ (fun b m => ?_) v e
      have m := List.mem_reverse.mp m
      exact ⟨hf, hb b m, native_part hn (List.mem_cons_of_mem _
        (List.mem_flatMap.mpr ⟨b, m, by simp⟩))⟩
  case veto =>
    intros
    exact fun Γ T ht v e => by cases e
  case isValue =>
    intros
    refine of_rule fun Γ T v e hf hr hw hn => ?_
    cases e; cases hr; exact .item .boolean
  case isVeto =>
    intros
    refine of_rule fun Γ T v e hf hr hw hn => ?_
    cases e; cases hr; exact .item .boolean
  case isWaits =>
    intros
    exact fun Γ T ht v e => by cases e
  case self =>
    intros
    rename_i hi
    refine of_rule fun Γ T v e hf hr hw hn => ?_
    cases e
    obtain ⟨ht, hd⟩ := frame_inst' hf hi
    cases hr with
    | self hd' =>
      cases hd.symm.trans hd'
      exact .item (.instance ht (Finset.mem_singleton_self _))
  case project =>
    intros
    rename_i Φ t label i D s o he hD hs _ ih1 ih2
    refine of_rule fun Γ T v e hf hr hw hn => ?_
    have hne : Native P Γ.definition t := native_part hn (by simp [Term.parts])
    -- The field, of the definition of the instance.
    have key : InstanceTyped P S σ i → FieldFits P S i.definition label t T →
        ValueTyped P S σ Φ v T := by
      intro hi hfit
      obtain ⟨D', T', s', hD', hT, hs', hfits, hwf⟩ := field_exists hP hfit
      cases hD.symm.trans hD'
      cases hs.symm.trans hs'
      have hv := ih2 _ _ (field_typed hP hi hD hs hT) v e
      have hp : ∀ ρ, t.path = some ρ → Denotes P σ Φ ρ i := by
        intro ρ hρ
        unfold Denotes
        rwa [← path_spells hρ]
      exact value_fits (value_lift hP hD hp hwf hv) hfits (grounded hw)
    cases hr with
    | project ht hfit _ =>
      obtain ⟨j, e, hi, hd⟩ := instance_of (item_of (ih1 _ _ ⟨hf, ht, hne⟩ _ rfl))
      cases e
      exact key hi (hfit _ hd)
    | projectRow ht hfit _ =>
      cases item_of (ih1 _ _ ⟨hf, ht, hne⟩ _ rfl) with
      | row _ hi => exact key hi hfit
  case noInstance =>
    intros
    rename_i hn _
    exact fun Γ T ht v e => absurd e (hn v)
  case apply =>
    intros
    refine of_rule fun Γ T v e hf hr hw hn => ?_
    cases e
    have ht : HasType P S Γ _ T := .fits hr hw (fits_refl T) hw
    have hr' := hr
    cases hr' with
    | apply => exact .item (.instance (.applied hf ht hn) (Finset.mem_singleton_self _))
  case implicit =>
    intros
    rename_i hb _ ih
    refine of_rule fun Γ T v e hf hr hw hn => ?_
    cases hr with
    | implicit hg _ =>
      obtain ⟨Γ', ht⟩ := (bindings hP hf _).2 _ _ hb
      exact value_moves (ih _ _ ht v e)
        (moves_free (hP.implicits _ _ (List.getElem?_eq_getElem hg)).1)
  case rootBinding =>
    intros
    rename_i ht _ ih
    refine of_rule fun Γ T v e hf hr hw hn => ?_
    cases hr with
    | implicit hg _ =>
      obtain ⟨hfree, -, L, -, hT⟩ := hP.implicits _ _ ht
      exact value_moves (ih .root _ ⟨.root, hT, native_term (List.mem_of_getElem? ht)⟩ v e)
        (moves_free hfree)
  case list =>
    intros
    refine of_rule fun Γ T v e hf hr hw hn => ?_
    cases e
    cases hr with
    | list ht =>
      refine .list (by simp) fun ℓ hℓ => ?_
      obtain ⟨t, hm, rfl⟩ := List.mem_map.mp hℓ
      exact .term hf (ht t hm) (native_part hn hm) (moves_refl _ _)
  case noList =>
    intros
    rename_i hn _
    exact fun Γ T ht v e => absurd e (hn v)
  case map =>
    intros
    rename_i ih
    refine of_rule fun Γ T v e hf hr hw hn => ?_
    cases e
    cases hr with
    | map hd he hb =>
      exact map_typed hf hd (ih _ _ ⟨hf, he, native_part hn (by simp [Term.parts])⟩ _ rfl) hb
        (native_part hn (by simp [Term.parts]))
  case collect =>
    intros
    rename_i ho _ _ hs ih1 ih2
    refine of_rule fun Γ T v e hf hr hw hn => ?_
    subst e
    obtain ⟨vs, hvs, hv⟩ := strict_value hs
    exact collect_typed hf hr hn ho (fun Γ T ht => ih1 Γ T ht _ rfl) (ih2 vs hvs) hv
  case find =>
    intros
    rename_i ih1 ih2
    refine of_rule fun Γ T v e hf hr hw hn => ?_
    cases hr with
    | find hd he hb =>
      refine ih2 _ _ (fun x hx => ?_) v e
      obtain ⟨ℓ, hℓ, rfl⟩ := List.mem_map.mp hx
      cases ih1 _ _ ⟨hf, he, native_part hn (by simp [Term.parts])⟩ _ rfl with
      | list _ ht => exact ht ℓ hℓ
  case quantifier =>
    intros
    rename_i hj _ _
    refine of_rule fun Γ T v e hf hr hw hn => ?_
    subst e
    cases hr with | quantifier => exact .item (boolean_item (junction_boolean hj))
  case noEnd =>
    intros
    rename_i hn _
    exact fun Γ T ht v e => absurd e (hn v)
  case «end» =>
    intros
    rename_i hl _ ih1 ih2
    refine of_rule fun Γ T v e hf hr hw hn => ?_
    cases hr with
    | «end» he =>
      cases ih1 _ _ ⟨hf, he, native_part hn (by simp [Term.parts])⟩ _ rfl with
      | list _ ht =>
        refine ih2 _ _ (ht _ ?_) v e
        split at hl
        · exact List.mem_of_getLast? hl
        · exact List.mem_of_head? hl
  case empty =>
    intros
    exact fun Γ T ht v e => by cases e
  case quantity =>
    intros
    rename_i ho hs ih _
    refine of_rule fun Γ T v e hf hr hw hn => ?_
    subst e
    obtain ⟨scale, hv⟩ := scaled_value hs
    obtain ⟨rfl, -, -⟩ := inUnit_value (Option.some.inj hv)
    cases hr with
    | @quantity _ _ _ _ U _ O _ _ hω _ _ =>
      exact .item (sizes_item (m := ⟨_, U, O⟩) (owns_sizes hf hω hw ho ih))
  case noQuantity =>
    intros
    rename_i ho _
    exact fun Γ T ht v e => absurd e (owns_without ho v)
  case magnitude =>
    intros
    rename_i hs _ _
    refine of_rule fun Γ T v e hf hr hw hn => ?_
    subst e
    obtain ⟨scale, hv⟩ := scaled_value hs
    obtain ⟨rfl, -⟩ := magnitudeIn_value (Option.some.inj hv)
    cases hr with | magnitude => exact .item .number
  case noMagnitude =>
    intros
    rename_i hn _
    exact fun Γ T ht v e => absurd e (hn v)
  case keep =>
    intros
    rename_i hs ih
    refine of_rule fun Γ T v e hf hr hw hn => ?_
    subst e
    obtain ⟨vs, hvs, hv⟩ := strict_value hs
    exact keep_typed hf hr (fun e he => native_part hn he) (walks_vals ih hvs) hv
  case fresh =>
    intros
    rename_i ho _ hs ih1 ih2
    refine of_rule fun Γ T v e hf hr hw hn => ?_
    subst e
    obtain ⟨vs, hvs, hv⟩ := strict_value hs
    obtain ⟨q, -, rfl⟩ := measured_value hv
    exact fresh_typed hf hr hw ho ih1
  case noFresh =>
    intros
    rename_i ho _
    exact fun Γ T ht v e => absurd e (owns_without ho v)
  case total =>
    intros
    rename_i ho _ hs _ ih _
    refine of_rule fun Γ T v e hf hr hw hn => ?_
    subst e
    obtain ⟨vs, hvs, hv⟩ := strict_value hs
    obtain ⟨q, -, rfl⟩ := measured_value hv
    exact total_typed hf hr hw ho ih
  case noAddends =>
    intros
    rename_i hn _
    exact fun Γ T ht v e => absurd e (hn v)
  case noTotal =>
    intros
    rename_i ho _ _
    exact fun Γ T ht v e => absurd e (owns_without ho v)
  case nobody =>
    intros
    intro e w h; cases h
  case somebody =>
    intros
    rename_i ih
    intro e w h h' Γ ds ht
    cases h
    cases h'
    obtain ⟨i, e, h1, h2⟩ := instance_of (item_of (ih _ _ ht _ rfl))
    cases e
    exact ⟨h1, h2⟩
  case unknown =>
    intros
    exact fun e w h h' => by cases h'
  case literals =>
    intros
    trivial
  case scales =>
    intros
    trivial
  case ready =>
    intros
    intro Φ T ht v e
    cases e
    cases ht with | ready h => exact h
  case term =>
    intros
    rename_i he ih
    intro Φ T ht v e
    cases ht with
    | term hf hT hn hm => exact value_moves (ih _ _ ⟨hf, hT, hn⟩ v e) hm
    | veto => subst e; cases he
  case nowhere =>
    intro Φ T ht v e; cases e
  case here =>
    intros
    rename_i ih
    exact fun Φ T ht => ih Φ T (ht _ List.mem_cons_self)
  case later =>
    intros
    rename_i ih
    exact fun Φ T ht => ih Φ T fun x hx => ht x (List.mem_cons_of_mem _ hx)
  case stops =>
    intros
    rename_i hn _
    exact fun Φ T ht v e => absurd e (hn v)
  case argument =>
    intros
    rename_i ha he ih
    exact fun D hi hD hp => gives_argument hi ha he ih
  case request =>
    intros
    rename_i ha hg hm _ ho
    exact fun D hi hD hp => gives_request hP hσ hi hD hp ha hg hm ho
  case measures =>
    intros
    rename_i ha hg hgi hm ho hs ih _
    exact fun D hi hD hp => gives_measures hP hσ hi hD hp ha hg hgi hm ho ih hs
  case noMeasures =>
    intros
    rename_i ho _
    exact fun D hi hD hp v e => absurd e (owns_without ho v)
  case rows =>
    intros
    rename_i ha hg hd _
    intro D hi hD hp v e
    cases e
    exact gives_rows hP hσ hi hD hp ha hg hd
  case invalid =>
    intros
    exact fun D hi hD hp v e => by cases e
  case default =>
    intros
    rename_i ha hg hd _ ih
    exact fun D hi hD hp => ih _ _ (default_typed hP hi hD hp hd)
  case noElements =>
    intros
    rename_i hl
    intro D hi hD hp v e
    cases e
    exact gives_none hP hD hp hl
  case nothing =>
    intros
    intro D hi hD hp v e; cases e
  case without =>
    intros
    trivial
  case value =>
    intros
    trivial
  case all =>
    intros
    trivial
  case fails =>
    intros
    trivial
  case holds =>
    intros
    trivial
  case waits =>
    intros
    trivial
  case done =>
    intro vs e; cases vs with | nil => exact .nil | cons => cases e
  case stops =>
    intros
    intro vs e
    cases vs with
    | nil => cases e
    | cons => cases e
  case goes =>
    intros
    rename_i ih1 ih2
    intro vs e
    cases vs with
    | nil => cases e
    | cons u vs =>
      simp only [List.map_cons, List.cons.injEq, Outcome.value.injEq] at e
      obtain ⟨rfl, e⟩ := e
      exact .cons (fun Γ T ht => ih1 Γ T ht _ rfl) (ih2 vs e)
  case waits =>
    intros
    intro vs e
    cases vs with
    | nil => cases e
    | cons => cases e
  case ended =>
    intros
    trivial
  case absorbs =>
    intros
    trivial
  case passes =>
    intros
    trivial
  case without =>
    intros
    trivial
  case otherwise =>
    intros
    rename_i ih
    exact fun Γ T hd _ => ih Γ T hd
  case yes =>
    intros
    rename_i ih
    exact fun Γ T _ hb => ih Γ T (hb _ List.mem_cons_self)
  case no =>
    intros
    rename_i ih
    exact fun Γ T hd hb => ih Γ T hd fun b m => hb b (List.mem_cons_of_mem _ m)
  case stops =>
    intros
    rename_i hn _
    exact fun Γ T hd hb v e => absurd e (hn v)

/-! ## The sites that are read -/

theorem owns_typed (hP : ProgramTyped P S) (hσ : RequestTyped P S σ) {Φ : Frame} {ω : Option Term}
    {x : Owner} (h : Owns P σ Φ ω x) : OwnsTyped P S σ Φ ω x := by
  intro e w he hx Γ ds ht
  subst hx
  rcases owns_evaluates h with ⟨-, e'⟩ | ⟨e', i, h1, h2, h3⟩
  · cases e'
  · cases he.symm.trans h1
    cases h2
    obtain ⟨j, e, h1, h2⟩ := instance_of (item_of (sound hP hσ h3 _ _ ht _ rfl))
    cases e
    exact ⟨h1, h2⟩

theorem gives_typed (hP : ProgramTyped P S) (hσ : RequestTyped P S σ) {i : Instance} {x : Nat}
    {p : Parameter} {f : Nat → Outcome} {o : Outcome} (h : Gives P σ i x p f o) :
    GivesTyped P S σ i x p o := by
  intro D hi hD hp
  cases h with
  | argument ha he => exact gives_argument hi ha he (sound hP hσ he)
  | request ha hg hm _ ho => exact gives_request hP hσ hi hD hp ha hg hm ho
  | measures ha hg hgi hm ho hs =>
    exact gives_measures hP hσ hi hD hp ha hg hgi hm ho (owns_typed hP hσ ho) hs
  | noMeasures _ _ _ _ ho => exact fun v e => absurd e (owns_without ho v)
  | rows ha hg hd _ =>
    intro v e
    cases e
    exact gives_rows hP hσ hi hD hp ha hg hd
  | invalid => intro v e; cases e
  | default ha hg hd he => exact sound hP hσ he _ _ (default_typed hP hi hD hp hd)
  | noElements _ _ _ hl =>
    intro v e
    cases e
    exact gives_none hP hD hp hl
  | nothing => intro v e; cases e

theorem given_outcome (hP : ProgramTyped P S) (hσ : RequestTyped P S σ) {i : Instance} {x : Nat}
    {o : Outcome} (hs : SiteTyped P S σ (.given i x)) (h : Derives P σ (.given i x) o) :
    OutcomeTyped P S σ i.frame o (S.parameter i.definition x) := by
  cases hs with
  | @given _ D _ hi hD hx ha =>
    have hp := List.getElem?_eq_getElem hx
    cases hk : σ (i.path ++ [.label (D.parameters[x]).label]) with
    | some g =>
      exact gives_typed hP hσ ((h.meets D _ hD hp ha).1 g hk) D hi hD hp
    | none =>
      cases h with
      | mk hr _ =>
        cases hr with
        | «given» hD' hp' hr =>
          cases hD.symm.trans hD'
          cases hp.symm.trans hp'
          cases hr with
          | plain hg => cases hk.symm.trans hg
          | measures hg => cases hk.symm.trans hg
          | rows hg => cases hk.symm.trans hg
          | invalid hg => cases hk.symm.trans hg
          | noElements _ hl =>
            intro v e
            cases e
            exact gives_none hP hD hp hl
          | nothing => intro v e; cases e

theorem parameter_outcome (hP : ProgramTyped P S) (hσ : RequestTyped P S σ) {i : Instance} {x : Nat}
    {o : Outcome} (hs : SiteTyped P S σ (.parameter i x)) (h : Derives P σ (.parameter i x) o) :
    OutcomeTyped P S σ i.frame o (S.parameter i.definition x) := by
  cases hs with
  | parameter hi hD hx =>
    exact sound hP hσ (h.meets i.frame rfl) _ _ (parameter_typed hP hi hD hx)

/-- The value of a typed site has a type. -/
theorem site_value (hP : ProgramTyped P S) (hσ : RequestTyped P S σ) {s : Site} {o : Outcome}
    {v : Value} (hs : SiteTyped P S σ s) (h : Derives P σ s o) (e : o = .value v) :
    ∃ Φ T, ValueTyped P S σ Φ v T := by
  cases s with
  | term Φ t => cases hs with | term ht => exact ⟨_, _, sound hP hσ h.evaluates _ _ ht v e⟩
  | parameter i x => exact ⟨_, _, parameter_outcome hP hσ hs h v e⟩
  | «given» i x => exact ⟨_, _, given_outcome hP hσ hs h v e⟩

theorem site_thunk {Φ Φ' : Frame} {t : Term} {T : Ty} (h : ThunkTyped P S σ Φ (.term Φ' t) T) :
    SiteTyped P S σ (.term Φ' t) := by
  cases h with
  | term hf ht hn _ => exact .term ⟨hf, ht, hn⟩
  | veto hf => exact .term (veto_typed ⟨_, rfl⟩ hf)

theorem site_body (hP : ProgramTyped P S) {i : Instance} {D : Definition} {q : Result}
    (hi : InstanceTyped P S σ i) (hD : P.definitionOf i = some D) (hq : q ∈ D.results) :
    SiteTyped P S σ (.term i.frame q.body) := by
  obtain ⟨r, hr⟩ := List.mem_iff_getElem?.mp hq
  exact .term (body_typed hP hi hD hr).2

theorem holds_typed (hP : ProgramTyped P S) {v : Value} {s : Site} (h : Holds P v s) :
    ∀ Φ T, ValueTyped P S σ Φ v T → SiteTyped P S σ s := by
  have hinst : ∀ {i : Instance} {Φ : Frame} {T : Ty}, ValueTyped P S σ Φ (.instance i) T →
      InstanceTyped P S σ i := by
    intro i Φ T hv
    cases hv with
    | item h =>
      cases h with
      | «instance» hi _ => exact hi
      | row _ hi => exact hi
  induction h with
  | element hℓ =>
    intro Φ T hv
    cases hv with
    | item h => cases h
    | list _ ht => exact site_thunk (ht _ hℓ)
  | item hℓ _ ih =>
    intro Φ T hv
    cases hv with
    | item h => cases h
    | list _ ht => cases ht _ hℓ with | ready h => exact ih _ _ h
  | parameter hD hp =>
    exact fun Φ T hv => .parameter (hinst hv) hD (List.getElem?_eq_some_iff.mp hp).1
  | result hD hq => exact fun Φ T hv => site_body hP (hinst hv) hD hq

/-- Every site of reads has a property. -/
def AllSites (p : Site → Prop) (rs : List Read) : Prop := ∀ r ∈ rs, p r.site

/-- Reads have derivations. -/
def AllDerived (P : Program) (σ : Request) (rs : List Read) : Prop :=
  ∀ r ∈ rs, Derives P σ r.site r.outcome

variable {p : Site → Prop}

theorem allSites_nil : AllSites p [] := fun r h => by cases h

theorem allSites_cons {r : Read} {rs : List Read} (h : p r.site)
    (h' : AllSites p rs) : AllSites p (r :: rs) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact h' x hx

theorem allSites_one {s : Site} {o : Outcome} (h : p s) :
    AllSites p [⟨s, o⟩] := allSites_cons h allSites_nil

theorem derived_tail {r : Read} {rs : List Read} (h : AllDerived P σ (r :: rs)) : AllDerived P σ rs :=
  fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem walk_sites {stops : Outcome → Prop} {ss : List Site} {rs : List Read}
    (h : Walk stops ss rs) : (∀ s ∈ ss, p s) → AllSites p rs := by
  induction h with
  | done => exact fun _ => allSites_nil
  | stop _ => exact fun hs => allSites_one (hs _ List.mem_cons_self)
  | go _ _ ih =>
    exact fun hs => allSites_cons (hs _ List.mem_cons_self)
      (ih fun s m => hs s (List.mem_cons_of_mem _ m))

theorem strictly_sites {ss : List Site} {f : List Value → Option Outcome} {o : Outcome}
    {rs : List Read} (h : Strictly ss f o rs) (hs : ∀ s ∈ ss, p s) :
    AllSites p rs := by
  cases h with | mk hw _ => exact walk_sites hw hs

theorem joined_sites {β : Bool} {ss : List Site} {o : Outcome} {rs : List Read}
    (h : Joined β ss o rs) (hs : ∀ s ∈ ss, p s) : AllSites p rs := by
  cases h with | mk hw _ => exact walk_sites hw hs

theorem headed_sites {s : Site} {rest : Value → Outcome → List Read → Prop} {o : Outcome}
    {rs : List Read} (h : Headed s rest o rs) (hd : AllDerived P σ rs) (hs : p s)
    (hr : ∀ v rs, Derives P σ s (.value v) → rest v o rs → AllDerived P σ rs → AllSites p rs) :
    AllSites p rs := by
  cases h with
  | value h => exact allSites_cons hs (hr _ _ (hd _ List.mem_cons_self) h (derived_tail hd))
  | without _ => exact allSites_one hs

theorem chosen_sites {last : Outcome → List Read → Prop} {cs : List (Site × Site)}
    {o : Outcome} {rs : List Read} (h : Chosen last cs o rs)
    (hl : ∀ o rs, last o rs → AllSites p rs) :
    (∀ c ∈ cs, p c.1 ∧ p c.2) → AllSites p rs := by
  induction h with
  | last h => exact fun _ => hl _ _ h
  | yes =>
    intro hc
    obtain ⟨h1, h2⟩ := hc _ List.mem_cons_self
    exact allSites_cons h1 (allSites_one h2)
  | no _ ih =>
    intro hc
    exact allSites_cons (hc _ List.mem_cons_self).1 (ih fun c m => hc c (List.mem_cons_of_mem _ m))
  | stops _ => exact fun hc => allSites_one (hc _ List.mem_cons_self).1

theorem checked_sites {i : Instance} {f : Nat → Outcome} {v : Value} {cs : List Predicate}
    {os : List Outcome} {rs : List Read} (h : Checked i f v cs os rs) :
    (∀ c ∈ cs, p (.term (.mk i [.ready v]) c.condition)) → AllSites p rs := by
  induction h with
  | done => exact fun _ => allSites_nil
  | stop _ => exact fun hc => allSites_one (hc _ List.mem_cons_self)
  | go _ _ ih =>
    exact fun hc => allSites_cons (hc _ List.mem_cons_self)
      (ih fun c m => hc c (List.mem_cons_of_mem _ m))

theorem forced_typed {ℓ : Thunk} {o : Outcome} {rs : List Read} {Φ : Frame} {T : Ty}
    (h : Forced ℓ o rs) (ht : ThunkTyped P S σ Φ ℓ T) : AllSites (SiteTyped P S σ) rs := by
  cases h with
  | ready => exact allSites_nil
  | term => exact allSites_one (site_thunk ht)

theorem scales_typed (hP : ProgramTyped P S) {F : Nat} {us : List Nat} {w : Instance} {x : Frame × Term}
    (hw : InstanceTyped P S σ w) (hx : x ∈ P.scaleTerms F us w) : SiteTyped P S σ (.term x.1 x.2) := by
  unfold Program.scaleTerms at hx
  obtain ⟨u, -, h⟩ := List.mem_filterMap.mp hx
  split at h
  · rename_i ds hu
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp h
    have hm := List.mem_of_find?_eq_some hd
    have he : d.1 = w.definition := by simpa using List.find?_some hd
    obtain ⟨-, -, hds⟩ := hP.units F u _ hu
    obtain ⟨-, L, -, ht⟩ := hds d hm
    refine .term ⟨frame_of hw rfl rfl, he ▸ ht, ?_⟩
    have := native_term (terms_scale hu hm)
    rwa [he] at this
  · cases h

theorem sized_typed (hP : ProgramTyped P S) {F : Nat} {us : List Nat}
    {f : (Nat → ℚ) → Option Outcome} {w : Option Instance} {o : Outcome} {rs : List Read}
    (h : Sized P F us f w o rs) (hw : ∀ i, w = some i → InstanceTyped P S σ i) :
    AllSites (SiteTyped P S σ) rs := by
  cases h with
  | literals => exact allSites_nil
  | scales h =>
    refine strictly_sites h fun s hs => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hs
    exact scales_typed hP (hw _ rfl) hx

/-- The owner term is typed, where there is one. -/
def OwnerTyped (P : Program) (S : Signature) (σ : Request) (Φ : Frame) (ω : Option Term) : Prop :=
  ∀ e, ω = some e → ∃ Γ ds, TermTyped P S σ Φ Γ e (.item (.inst ds))

theorem owned_typed (hP : ProgramTyped P S) (hσ : RequestTyped P S σ) {Φ : Frame} {ω : Option Term}
    {rest : Option Instance → Outcome → List Read → Prop} {o : Outcome} {rs : List Read}
    (h : Owned Φ ω rest o rs) (hd : AllDerived P σ rs) (hω : OwnerTyped P S σ Φ ω)
    (hr : ∀ w rs, (∀ i, w = some i → InstanceTyped P S σ i) → rest w o rs → AllDerived P σ rs →
      AllSites (SiteTyped P S σ) rs) : AllSites (SiteTyped P S σ) rs := by
  cases h with
  | nobody _ h => exact hr _ _ (fun i e => by cases e) h hd
  | somebody e h =>
    obtain ⟨Γ, ds, ht⟩ := hω _ e
    refine headed_sites h hd (.term ht) ?_
    rintro v rs hD ⟨w, rfl, h⟩ hd
    obtain ⟨j, e, hj, -⟩ := instance_of (item_of (sound hP hσ hD.evaluates _ _ ht _ rfl))
    cases e
    exact hr _ _ (fun i e => by cases e; exact hj) h hd

/-- The owner term is typed in a scope, where there is one. -/
def OwnerIn (P : Program) (S : Signature) (Γ : Scope) (ω : Option Term) : Prop :=
  ∀ e, ω = some e → ∃ π ds, e.path = some π ∧ HasType P S Γ e (.item (.inst ds))

theorem origin_owner {Γ : Scope} {ω : Option Term} {o : Origin} (h : OriginOf P S Γ ω o) :
    OwnerIn P S Γ ω := by
  intro e he
  cases h with
  | nobody => cases he
  | path hπ ht => cases he; exact ⟨_, _, hπ, ht⟩

theorem owner_of {Φ : Frame} {Γ : Scope} {ω : Option Term} (hf : FrameTyped P S σ Φ Γ)
    (h : OwnerIn P S Γ ω) : OwnerTyped P S σ Φ ω := by
  intro e he
  obtain ⟨π, ds, hπ, ht⟩ := h e he
  exact ⟨Γ, ds, hf, ht, native_path hπ⟩

theorem no_owner {Γ : Scope} : OwnerIn P S Γ none := fun _ e => by cases e

theorem types_mem {Γ : Scope} : ∀ {es : List Term} {Es : List Base}, HasTypes P S Γ es Es →
    ∀ e ∈ es, ∃ T, HasType P S Γ e T
  | [], _, _, e, he => by cases he
  | _ :: es, _, ht, e, he => by
    cases ht with
    | cons h ht =>
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨_, h⟩
      · exact types_mem ht e he

theorem one_mem {Γ : Scope} {a : Term} {T : Ty} (ha : HasType P S Γ a T) :
    ∀ e ∈ [a], ∃ T, HasType P S Γ e T := by
  intro e he
  rw [List.mem_singleton.mp he]
  exact ⟨_, ha⟩

theorem two_mem {Γ : Scope} {a b : Term} {T T' : Ty} (ha : HasType P S Γ a T)
    (hb : HasType P S Γ b T') : ∀ e ∈ [a, b], ∃ T, HasType P S Γ e T := by
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact ⟨_, ha⟩
  · rw [List.mem_singleton.mp he]
    exact ⟨_, hb⟩

theorem primitive_operands {Γ : Scope} {op : Operator} {es : List Term} {T : Ty}
    (hr : RuleType P S Γ (.primitive op es) T) : ∀ e ∈ es, ∃ T, HasType P S Γ e T := by
  cases hr with
  | plain _ h _ => exact types_mem h
  | comparison _ ha hb => exact two_mem ha hb
  | scaling _ h _ _ => exact types_mem h
  | shiftDuration ha hb => exact two_mem ha hb
  | shiftCalendar ha hb => exact two_mem ha hb
  | range ha hb => exact two_mem ha hb
  | lower ha => exact one_mem ha
  | upper ha => exact one_mem ha
  | member ha hb => exact two_mem ha hb
  | memberMeasure ha hb => exact two_mem ha hb
  | append ha hb => exact two_mem ha hb
  | top ha hb => exact two_mem ha hb
  | entry he h _ =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, he⟩
    · exact types_mem h x hx
  | lookup he h _ =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, he⟩
    · exact types_mem h x hx

theorem keep_operands {Γ : Scope} {op : Operator} {es : List Term} {j : Nat} {T : Ty}
    (hr : RuleType P S Γ (.keep op es j) T) : ∀ e ∈ es, ∃ T, HasType P S Γ e T := by
  cases hr with
  | keepSum _ ha hb => exact two_mem ha hb
  | keepLeft _ ha hb => exact two_mem ha hb
  | keepRight ha _ hb => exact two_mem ha hb
  | keepAbsolute ha => exact one_mem ha
  | keepRound _ ha => exact one_mem ha
  | keepStep _ ha hb => exact two_mem ha hb

theorem fresh_operands {Γ : Scope} {op : Operator} {es : List Term} {F : Nat} {ω : Option Term}
    {T : Ty} (hr : RuleType P S Γ (.fresh op es F ω) T) :
    (∀ e ∈ es, ∃ T, HasType P S Γ e T) ∧ OwnerIn P S Γ ω := by
  cases hr with
  | looseSum _ ha hb => exact ⟨two_mem ha hb, no_owner⟩
  | looseLeft _ ha hb => exact ⟨two_mem ha hb, no_owner⟩
  | looseRight ha _ hb => exact ⟨two_mem ha hb, no_owner⟩
  | looseAbsolute ha => exact ⟨one_mem ha, no_owner⟩
  | looseRound _ ha => exact ⟨one_mem ha, no_owner⟩
  | looseStep _ ha hb => exact ⟨two_mem ha hb, no_owner⟩
  | fresh _ h _ hω => exact ⟨types_mem h, origin_owner hω⟩
  | spanDuration ha _ hω => exact ⟨one_mem ha, origin_owner hω⟩
  | spanCalendar ha _ hω => exact ⟨one_mem ha, origin_owner hω⟩

/-- A list operator: its list and its body are typed. -/
structure Operated (P : Program) (S : Signature) (Γ : Scope) (e b : Term) : Prop where
  scope : Γ.definition ≠ none
  typed : ∃ E n E', HasType P S Γ e (.list E n) ∧ HasType P S (Γ.bind E) b (.item E')

theorem each_operands {Γ : Scope} {op : ListOperator} {e b : Term} {T : Ty}
    (hr : RuleType P S Γ (.each op e b) T) : Operated P S Γ e b := by
  cases hr with
  | map hd he hb => exact ⟨hd, _, _, _, he, hb⟩
  | filter hd he hb => exact ⟨hd, _, _, _, he, hb⟩
  | quantifier hd he hb => exact ⟨hd, _, _, _, he, hb⟩
  | find hd he hb => exact ⟨hd, _, _, _, he, hb⟩
  | sort hd he hb => exact ⟨hd, _, _, _, he, hb⟩
  | sortMeasure hd he hb => exact ⟨hd, _, _, _, he, hb⟩
  | sum hd he hb => exact ⟨hd, _, _, _, he, hb⟩
  | product hd he hb => exact ⟨hd, _, _, _, he, hb⟩
  | unique hd he hb => exact ⟨hd, _, _, _, he, hb⟩
  | index hd he hb => exact ⟨hd, _, _, _, he, hb⟩

theorem total_operands {Γ : Scope} {F : Nat} {ω : Option Term} {e b : Term} {T : Ty}
    (hr : RuleType P S Γ (.total F ω e b) T) : Operated P S Γ e b ∧ OwnerIn P S Γ ω := by
  cases hr with
  | total hd he hω hb => exact ⟨⟨hd, _, _, _, he, hb⟩, origin_owner hω⟩
  | looseTotal hd he hb => exact ⟨⟨hd, _, _, _, he, hb⟩, no_owner⟩

theorem base_in_bind {Γ : Scope} {E E' : Base} {R : Option Reader} (h : BaseIn P Γ E') :
    BaseIn P { Γ.bind E with reader := R } E' := by
  have hroot : ∀ r, RootIn P Γ r → RootIn P { Γ.bind E with reader := R } r := by
    intro r hr
    cases r with
    | self => exact hr
    | parameter => exact hr
    | result => exact hr
    | binder k =>
      simp only [RootIn, Scope.bind, List.length_append] at hr ⊢
      omega
  have hm : ∀ m, MeasureIn P Γ m → MeasureIn P { Γ.bind E with reader := R } m := by
    intro m hm
    refine ⟨hm.some, hm.units, ?_⟩
    have := hm.origin
    cases ho : m.origin with
    | none => rw [ho] at this; exact this
    | several => rw [ho] at this; exact this
    | one π ds => rw [ho] at this; exact ⟨hroot _ this.1, this.2⟩
  cases E' with
  | boolean => trivial
  | scalar => trivial
  | measure m => exact hm m h
  | range R' =>
    cases R' with
    | scalar => exact h
    | measure m => exact hm m h
  | inst => exact h
  | row => exact h
  | index => exact h

theorem frame_reader {Φ : Frame} {Γ : Scope} {R : Option Reader} (h : FrameTyped P S σ Φ Γ)
    (hd : Γ.definition ≠ none) : FrameTyped P S σ Φ { Γ with reader := R } := by
  cases h with
  | root => exact absurd rfl hd
  | mk hi he hl hb => exact .mk hi he hl hb
  | provider hi he hl hb => exact .provider hi he hl hb

/-- The element of a frame that is extended by it. -/
theorem element_typed {Φ : Frame} {Γ : Scope} {E : Base} {ℓ : Thunk} (hf : FrameTyped P S σ Φ Γ)
    (hd : Γ.definition ≠ none) (hw : BaseIn P Γ E) (hℓ : ThunkTyped P S σ Φ ℓ (.item E)) :
    SiteTyped P S σ (.term (Φ.extend ℓ) (.binder Φ.bound.length)) := by
  have hf' : FrameTyped P S σ (Φ.extend ℓ) { Γ.bind E with reader := none } := by
    exact frame_reader (frame_extend hf hd hℓ) hd
  have hw' : WellFormed P { Γ.bind E with reader := none } (.item E) := base_in_bind hw
  refine .term ⟨hf', .fits (.binder (T := .item E) ?_ ?_) hw' (fits_refl _) hw',
    native_path (π := ⟨.binder _, []⟩) rfl⟩
  · rw [frame_bound hf]
    simp [Scope.bind]
  · intro r hr
    cases hr

theorem each_typed {Φ : Frame} {Γ : Scope} {E E' : Base} {b : Term} {ls : List Thunk}
    {op : ListOperator} {o : Outcome} {rs : List Read} (h : Each' P Φ b ls op o rs)
    (hf : FrameTyped P S σ Φ Γ) (hd : Γ.definition ≠ none) (hw : BaseIn P Γ E)
    (hl : ∀ ℓ ∈ ls, ThunkTyped P S σ Φ ℓ (.item E)) (hb : HasType P S (Γ.bind E) b (.item E'))
    (hn : Native P Γ.definition b) : AllSites (SiteTyped P S σ) rs := by
  have hbody : ∀ ℓ ∈ ls, SiteTyped P S σ (.term (Φ.extend ℓ) b) :=
    fun ℓ hℓ => .term ⟨frame_extend hf hd (hl ℓ hℓ), hb, hn⟩
  have hbodies : ∀ s ∈ ls.map (fun ℓ => Site.term (Φ.extend ℓ) b), SiteTyped P S σ s := by
    intro s hs
    obtain ⟨ℓ, hℓ, rfl⟩ := List.mem_map.mp hs
    exact hbody ℓ hℓ
  cases h with
  | map => exact allSites_nil
  | collect _ h => exact strictly_sites h hbodies
  | find h =>
    refine chosen_sites h ?_ ?_
    · rintro o rs ⟨-, rfl⟩
      exact allSites_nil
    · intro c hc
      obtain ⟨ℓ, hℓ, rfl⟩ := List.mem_map.mp hc
      exact ⟨hbody ℓ hℓ, element_typed hf hd hw (hl ℓ hℓ)⟩
  | quantifier h => exact joined_sites h hbodies

/-- The frame of the predicates of a parameter. -/
theorem predicate_typed (hP : ProgramTyped P S) {i : Instance} {D : Definition} {x : Nat}
    {p : Parameter} {v : Value} {c : Predicate} (hi : InstanceTyped P S σ i)
    (hD : P.definitionOf i = some D) (hp : D.parameters[x]? = some p) (hc : c ∈ p.predicates)
    (hv : ValueTyped P S σ i.frame v (S.parameter i.definition x)) :
    SiteTyped P S σ (.term (.mk i [.ready v]) c.condition) := by
  have hpt := (hP.definitions _ D hD).parameters x p hp
  refine .term ⟨.mk hi rfl rfl fun k ℓ T hk hT => ?_, hpt.predicates c hc,
    native_term (terms_condition hD hp hc)⟩
  cases k with
  | zero =>
    cases hk
    cases hT
    exact .ready (value_moves hv (moves_inst hpt.wellFormed rfl))
  | succ k => simp at hk

theorem refined_typed (hP : ProgramTyped P S) {i : Instance} {D : Definition} {x : Nat}
    {p : Parameter} {v : Value} {f : Nat → Outcome} {o : Outcome} {rs : List Read}
    (hi : InstanceTyped P S σ i) (hD : P.definitionOf i = some D) (hp : D.parameters[x]? = some p)
    (hv : ValueTyped P S σ i.frame v (S.parameter i.definition x))
    (h : Refined i f p.predicates v o rs) : AllSites (SiteTyped P S σ) rs := by
  cases h with
  | mk h _ => exact checked_sites h fun c hc => predicate_typed hP hi hD hp hc hv

theorem argument_site {i : Instance} {x : Nat} {Φ : Frame} {t : Term} (hi : InstanceTyped P S σ i)
    (ha : i.argument x = some (Φ, t)) : SiteTyped P S σ (.term Φ t) := by
  rcases argument_typed hi ha with ⟨Γ, ht, -⟩ | ⟨hv, Γ, hf⟩
  · exact .term ht
  · exact .term (veto_typed hv hf)

theorem gives_sites (hP : ProgramTyped P S) {i : Instance} {D : Definition} {x : Nat} {p : Parameter}
    {f : Nat → Outcome} {o : Outcome} {rs : List Read} (hi : InstanceTyped P S σ i)
    (hD : P.definitionOf i = some D) (hp : D.parameters[x]? = some p)
    (h : Gives' σ i x p f o rs) : AllSites (SiteTyped P S σ) rs := by
  have hx := (List.getElem?_eq_some_iff.mp hp).1
  cases h with
  | argument ha => exact allSites_one (argument_site hi ha)
  | request ha _ => exact allSites_one (.given hi hD hx ha)
  | default _ _ hd => exact allSites_one (.term (default_typed hP hi hD hp hd))
  | nothing ha _ _ => exact allSites_one (.given hi hD hx ha)

theorem provides_sites (hP : ProgramTyped P S) (hσ : RequestTyped P S σ) {i : Instance}
    {D : Definition} {x : Nat} {p : Parameter} {o : Outcome} {rs : List Read}
    (hi : InstanceTyped P S σ i) (hD : P.definitionOf i = some D) (hp : D.parameters[x]? = some p)
    (h : Provides P σ i p o rs) (hd : AllDerived P σ rs) : AllSites (SiteTyped P S σ) rs := by
  cases h with
  | plain => exact allSites_nil
  | rows => exact allSites_nil
  | noElements => exact allSites_nil
  | nothing => exact allSites_nil
  | invalid => exact allSites_nil
  | measures _ _ hm h =>
    refine owned_typed hP hσ h hd ?_ fun w rs hw hs _ => sized_typed hP hs hw
    obtain ⟨m, -, -, ⟨rfl, -⟩ | ⟨e, π, ds, rfl, -, -, ht⟩⟩ := owner_typed hP hi hD hp hm
    · exact fun _ e => by cases e
    · intro e' he'
      cases he'
      exact ⟨_, _, ht⟩

theorem field_site (hP : ProgramTyped P S) {i : Instance} {label : Nat} {s : Site}
    (hi : InstanceTyped P S σ i) (h : P.fieldSite i label = some s) : SiteTyped P S σ s := by
  obtain ⟨D, hD⟩ := definition_of hP hi
  simp only [Program.fieldSite, hD, Option.bind_eq_bind, Option.bind_some] at h
  split at h
  · rename_i x hx
    cases h
    exact .parameter hi hD (List.findIdx?_eq_some_iff_getElem.mp hx).1
  · obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
    exact site_body hP hi hD (List.mem_of_find?_eq_some hq)

theorem rule_of {Φ : Frame} {t : Term} (hs : SiteTyped P S σ (.term Φ t)) :
    ∃ Γ T, FrameTyped P S σ Φ Γ ∧ RuleType P S Γ t T ∧ WellFormed P Γ T ∧
      Native P Γ.definition t := by
  cases hs with
  | term ht =>
    cases ht.typed with
    | fits hr hw _ _ => exact ⟨_, _, ht.frame, hr, hw, ht.native⟩

theorem parts_sites {Φ : Frame} {Γ : Scope} {es : List Term} (hf : FrameTyped P S σ Φ Γ)
    (ht : ∀ e ∈ es, ∃ T, HasType P S Γ e T) (hn : ∀ e ∈ es, Native P Γ.definition e) :
    ∀ s ∈ es.map (fun e => Site.term Φ e), SiteTyped P S σ s := by
  intro s hs
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hs
  obtain ⟨T, hT⟩ := ht e he
  exact .term ⟨hf, hT, hn e he⟩

/-- Every site that a typed site reads is typed. -/
theorem reads_typed (hP : ProgramTyped P S) (hσ : RequestTyped P S σ) {s : Site} {o : Outcome}
    {rs : List Read} (hs : SiteTyped P S σ s) (h : Rule P σ s o rs) (hd : AllDerived P σ rs) :
    AllSites (SiteTyped P S σ) rs := by
  cases h with
  | boolean => exact allSites_nil
  | number => exact allSites_nil
  | ratio => exact allSites_nil
  | text => exact allSites_nil
  | date => exact allSites_nil
  | time => exact allSites_nil
  | «instant» => exact allSites_nil
  | self => exact allSites_nil
  | apply => exact allSites_nil
  | list => exact allSites_nil
  | veto => exact allSites_nil
  | binder hk h =>
    obtain ⟨Γ, T, hf, hr, hw, hn⟩ := rule_of hs
    cases hr with | binder hT _ => exact forced_typed h (frame_binder hf hk hT)
  | read hi =>
    obtain ⟨Γ, T, hf, hr, hw, hn⟩ := rule_of hs
    obtain ⟨ht, hd'⟩ := frame_inst' hf hi
    cases hr with
    | parameter he hD hx _ =>
      cases hd'.symm.trans he
      exact allSites_one (.parameter ht hD hx)
  | result hi hD hq =>
    obtain ⟨Γ, T, hf, hr, hw, hn⟩ := rule_of hs
    exact allSites_one (site_body hP (frame_inst' hf hi).1 hD (List.mem_of_getElem? hq))
  | implicit hb =>
    obtain ⟨Γ, T, hf, hr, hw, hn⟩ := rule_of hs
    obtain ⟨Γ', ht⟩ := (bindings hP hf _).2 _ _ hb
    exact allSites_one (.term ht)
  | rootBinding _ ht =>
    obtain ⟨-, -, L, -, hT⟩ := hP.implicits _ _ ht
    exact allSites_one (.term (Γ := .root) ⟨.root, hT, native_term (List.mem_of_getElem? ht)⟩)
  | parameter hD hp h _ =>
    cases hs with | parameter hi _ _ => exact gives_sites hP hi hD hp h
  | refined hD hp h _ hr =>
    cases hs with
    | parameter hi _ _ =>
      have hm : AllMeet P σ _ := fun r hr => (hd r hr).meets
      have hv := gives_typed hP hσ (h.gives hD hp hm.left) _ hi hD hp _ rfl
      intro r hmem
      rcases List.mem_append.mp hmem with hmem | hmem
      · exact gives_sites hP hi hD hp h r hmem
      · exact refined_typed hP hi hD hp hv hr r hmem
  | «given» hD hp h =>
    cases hs with | «given» hi _ _ _ => exact provides_sites hP hσ hi hD hp h hd
  | @project Φ e label _ _ h =>
    obtain ⟨Γ, T, hf, hr, hw, hn⟩ := rule_of hs
    have hne : Native P Γ.definition e := native_part hn (List.mem_singleton_self _)
    -- The operand is typed, and its value is a typed instance.
    have key : ∀ T', HasType P S Γ e T' → (∀ i, (∃ Φ', ValueTyped P S σ Φ' (.instance i) T') →
        InstanceTyped P S σ i) → AllSites (SiteTyped P S σ) rs := by
      intro T' hT' hi
      refine headed_sites h hd (.term ⟨hf, hT', hne⟩) ?_
      rintro v rs hD ⟨i, s, rfl, hs, rfl⟩ _
      have := sound hP hσ hD.evaluates _ _ ⟨hf, hT', hne⟩ _ rfl
      exact allSites_one (field_site hP (hi i ⟨_, this⟩) hs)
    cases hr with
    | project ht _ _ =>
      refine key _ ht ?_
      rintro i ⟨Φ', hv⟩
      obtain ⟨j, e, hj, -⟩ := instance_of (item_of hv)
      cases e
      exact hj
    | projectRow ht _ _ =>
      refine key _ ht ?_
      rintro i ⟨Φ', hv⟩
      cases item_of hv with | row _ hj => exact hj
  | primitive h =>
    obtain ⟨Γ, T, hf, hr, hw, hn⟩ := rule_of hs
    exact strictly_sites h (parts_sites hf (primitive_operands hr) fun e he => native_part hn he)
  | junction h =>
    obtain ⟨Γ, T, hf, hr, hw, hn⟩ := rule_of hs
    cases hr with
    | junction ht =>
      exact joined_sites h (parts_sites hf (fun e he => ⟨_, ht e he⟩) fun e he => native_part hn he)
  | choose h =>
    obtain ⟨Γ, T, hf, hr, hw, hn⟩ := rule_of hs
    cases hr with
    | choose hT hc hb =>
      refine chosen_sites h ?_ ?_
      · intro o rs h
        cases h
        exact allSites_one (.term ⟨hf, hT, native_part hn (by simp [Term.parts])⟩)
      · intro c m
        obtain ⟨b, hm, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp m)
        have hp : ∀ t ∈ [b.1, b.2], Native P Γ.definition t := fun t ht =>
          native_part hn (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨b, hm, ht⟩))
        exact ⟨.term ⟨hf, hc b hm, hp _ (by simp)⟩, .term ⟨hf, hb b hm, hp _ (by simp)⟩⟩
  | probe =>
    obtain ⟨Γ, T, hf, hr, hw, hn⟩ := rule_of hs
    cases hr with
    | isVeto ht => exact allSites_one (.term ⟨hf, ht, native_part hn (by simp [Term.parts])⟩)
  | each h =>
    obtain ⟨Γ, T, hf, hr, hw, hn⟩ := rule_of hs
    obtain ⟨hdef, E, n, E', he, hb⟩ := each_operands hr
    have hte : TermTyped P S σ _ Γ _ _ := ⟨hf, he, native_part hn (by simp [Term.parts])⟩
    refine headed_sites h hd (.term hte) ?_
    rintro v rs hD ⟨ls, rfl, h⟩ _
    obtain ⟨ls', e', -, hl⟩ := list_of (sound hP hσ hD.evaluates _ _ hte _ rfl)
    cases e'
    exact each_typed h hf hdef (wellFormed he) hl hb (native_part hn (by simp [Term.parts]))
  | «end» h =>
    obtain ⟨Γ, T, hf, hr, hw, hn⟩ := rule_of hs
    cases hr with
    | «end» he =>
      have hte : TermTyped P S σ _ Γ _ _ := ⟨hf, he, native_part hn (by simp [Term.parts])⟩
      refine headed_sites h hd (.term hte) ?_
      rintro v rs hD ⟨ls, rfl, h⟩ _
      obtain ⟨ls', e', -, hl⟩ := list_of (sound hP hσ hD.evaluates _ _ hte _ rfl)
      cases e'
      split at h
      · rename_i ℓ hℓ
        refine forced_typed h (hl ℓ ?_)
        split at hℓ
        · exact List.mem_of_getLast? hℓ
        · exact List.mem_of_head? hℓ
      · rw [h.2]
        exact allSites_nil
  | quantity h =>
    obtain ⟨Γ, T, hf, hr, hw, hn⟩ := rule_of hs
    cases hr with
    | quantity _ _ hω _ _ =>
      exact owned_typed hP hσ h hd (owner_of hf (origin_owner hω)) fun w rs hw hs _ => sized_typed hP hs hw
  | magnitude h =>
    obtain ⟨Γ, T, hf, hr, hw, hn⟩ := rule_of hs
    cases hr with
    | magnitude he _ _ _ =>
      have hte : TermTyped P S σ _ Γ _ _ := ⟨hf, he, native_part hn (by simp [Term.parts])⟩
      refine headed_sites h hd (.term hte) ?_
      rintro v rs hD ⟨q, F', w, rfl, h⟩ _
      obtain ⟨q', w', e', hz⟩ := item_sizes (item_of (sound hP hσ hD.evaluates _ _ hte _ rfl))
      cases e'
      exact sized_typed hP h hz.typed
  | keep h =>
    obtain ⟨Γ, T, hf, hr, hw, hn⟩ := rule_of hs
    exact strictly_sites h (parts_sites hf (keep_operands hr) fun e he => native_part hn he)
  | fresh h =>
    obtain ⟨Γ, T, hf, hr, hw, hn⟩ := rule_of hs
    obtain ⟨he, hω⟩ := fresh_operands hr
    refine owned_typed hP hσ h hd (owner_of hf hω) fun w rs _ h _ => ?_
    exact strictly_sites h (parts_sites hf he fun e m =>
      native_part hn (List.mem_append_right _ m))
  | @total Φ F ω e b _ _ h =>
    obtain ⟨Γ, T, hf, hr, hw, hn⟩ := rule_of hs
    obtain ⟨⟨hdef, E, n, E', he, hb⟩, hω⟩ := total_operands hr
    have hte : TermTyped P S σ Φ Γ e _ := ⟨hf, he, native_part hn (by simp [Term.parts])⟩
    have hnb : Native P Γ.definition b := native_part hn (by simp [Term.parts])
    refine headed_sites h hd (.term hte) ?_
    rintro v rs hD ⟨ls, rfl, h⟩ hd'
    obtain ⟨ls', e', -, hl⟩ := list_of (sound hP hσ hD.evaluates _ _ hte _ rfl)
    cases e'
    refine owned_typed hP hσ h hd' (owner_of hf hω) fun w rs _ h _ => ?_
    refine strictly_sites h fun s hs => ?_
    obtain ⟨ℓ, hℓ, rfl⟩ := List.mem_map.mp hs
    exact .term ⟨frame_extend hf hdef (hl ℓ hℓ), hb, hnb⟩

theorem demanded_typed (hP : ProgramTyped P S) (hσ : RequestTyped P S σ) {s t : Site}
    (h : Demanded P σ s t) : SiteTyped P S σ s → SiteTyped P S σ t := by
  induction h with
  | self => exact id
  | read hr hm _ ih => exact fun hs => ih (reads_typed hP hσ hs hr.1 hr.2 _ hm)

theorem swept_typed (hP : ProgramTyped P S) (hσ : RequestTyped P S σ) {s : Site}
    (h : Swept P σ s) : SiteTyped P S σ s := by
  induction h with
  | root hD hq => exact site_body hP (i := .root P.root) .root hD hq
  | holds _ hD hh ih =>
    obtain ⟨Φ, T, hv⟩ := site_value hP hσ ih hD rfl
    exact holds_typed hP hh Φ T hv

/-! ## The literals of a program are within the limits -/

theorem origin_mem {Γ : Scope} {ω : Option Term} (h : OwnerIn P S Γ ω) :
    ∀ e ∈ ω.toList, ∃ T, HasType P S Γ e T := by
  intro e he
  obtain ⟨π, ds, -, ht⟩ := h e (Option.mem_toList.mp he)
  exact ⟨_, ht⟩

/-- The parts of a typed term are typed, each in some scope, or veto terms. -/
theorem parts_typed {Γ : Scope} {t : Term} {T : Ty} (hr : RuleType P S Γ t T) :
    ∀ s ∈ t.parts, IsVeto s ∨ ∃ Γ T, HasType P S Γ s T := by
  intro s hs
  cases t with
  | boolean => cases hs
  | number => cases hs
  | ratio => cases hs
  | text => cases hs
  | date => cases hs
  | time => cases hs
  | «instant» => cases hs
  | parameter => cases hs
  | result => cases hs
  | binder => cases hs
  | veto => cases hs
  | self => cases hs
  | implicit => cases hs
  | primitive op es => exact .inr ⟨Γ, primitive_operands hr s hs⟩
  | keep op es j => exact .inr ⟨Γ, keep_operands hr s hs⟩
  | fresh op es F ω =>
    obtain ⟨he, hω⟩ := fresh_operands hr
    rcases List.mem_append.mp hs with hs | hs
    · exact .inr ⟨Γ, origin_mem hω s hs⟩
    · exact .inr ⟨Γ, he s hs⟩
  | junction β es => cases hr with | junction ht => exact .inr ⟨Γ, _, ht s hs⟩
  | choose d bs =>
    cases hr with
    | choose hd hc hb =>
      rcases List.mem_cons.mp hs with rfl | hs
      · exact .inr ⟨Γ, _, hd⟩
      · obtain ⟨b, hm, hs⟩ := List.mem_flatMap.mp hs
        rcases List.mem_cons.mp hs with rfl | hs
        · exact .inr ⟨Γ, _, hc b hm⟩
        · rw [List.mem_singleton.mp hs]
          exact .inr ⟨Γ, _, hb b hm⟩
  | isVeto e =>
    cases hr with
    | isVeto ht => exact .inr ⟨Γ, _, List.mem_singleton.mp hs ▸ ht⟩
  | project e label =>
    cases hr with
    | project ht => exact .inr ⟨Γ, _, List.mem_singleton.mp hs ▸ ht⟩
    | projectRow ht => exact .inr ⟨Γ, _, List.mem_singleton.mp hs ▸ ht⟩
  | apply f n arguments providers =>
    cases hr with
    | apply as bs _ _ _ _ _ _ _ ha _ hl _ _ hb _ =>
      rcases List.mem_append.mp hs with hs | hs
      · obtain ⟨⟨x, literal, t⟩, hm, rfl⟩ := List.mem_map.mp hs
        cases literal with
        | true => exact .inr ⟨_, _, hl x t hm⟩
        | false =>
          by_cases hv : IsVeto t
          · exact .inl hv
          · exact .inr ⟨_, _, ha x t hm hv⟩
      · obtain ⟨⟨g, t⟩, hm, rfl⟩ := List.mem_map.mp hs
        exact .inr ⟨_, _, hb g t hm⟩
  | list es => cases hr with | list ht => exact .inr ⟨Γ, _, ht s hs⟩
  | each op e b =>
    obtain ⟨-, E, n, E', he, hb⟩ := each_operands hr
    rcases List.mem_cons.mp hs with rfl | hs
    · exact .inr ⟨_, _, he⟩
    · exact .inr ⟨_, _, List.mem_singleton.mp hs ▸ hb⟩
  | «end» last e =>
    cases hr with
    | «end» ht => exact .inr ⟨Γ, _, List.mem_singleton.mp hs ▸ ht⟩
  | quantity n F u ω =>
    cases hr with
    | quantity _ _ hω _ _ => exact .inr ⟨Γ, origin_mem (origin_owner hω) s hs⟩
  | magnitude e F u =>
    cases hr with
    | magnitude ht => exact .inr ⟨Γ, _, List.mem_singleton.mp hs ▸ ht⟩
  | total F ω e b =>
    obtain ⟨⟨-, E, n, E', he, hb⟩, hω⟩ := total_operands hr
    rcases List.mem_append.mp hs with hs | hs
    · exact .inr ⟨Γ, origin_mem hω s hs⟩
    · rcases List.mem_cons.mp hs with rfl | hs
      · exact .inr ⟨_, _, he⟩
      · exact .inr ⟨_, _, List.mem_singleton.mp hs ▸ hb⟩

theorem allowed_typed {Γ : Scope} {t : Term} {T : Ty} (hr : RuleType P S Γ t T) : Allowed t := by
  cases t with
  | number => cases hr; assumption
  | ratio => cases hr; assumption
  | text => cases hr; assumption
  | date => cases hr; assumption
  | time => cases hr; assumption
  | _ => trivial

/-- The literals in a typed term are within the limits. -/
theorem literals_typed {t s : Term} (h : Occurs t s) :
    (IsVeto t ∨ ∃ Γ T, HasType P S Γ t T) → Allowed s := by
  induction h with
  | self =>
    rintro (⟨kind, message, rfl⟩ | ⟨Γ, T, ht⟩)
    · trivial
    · cases ht with | fits hr _ _ _ => exact allowed_typed hr
  | part hs _ ih =>
    rintro (⟨kind, message, rfl⟩ | ⟨Γ, T, ht⟩)
    · cases hs
    · cases ht with | fits hr _ _ _ => exact ih (parts_typed hr _ hs)

theorem literals_of {Γ : Scope} {t : Term} {T : Ty} (h : HasType P S Γ t T) : Literals t :=
  fun _ hs => literals_typed hs (.inr ⟨Γ, T, h⟩)

/-- What the limits of values rest on: the literals of the program, and the values of the request. -/
structure Limited (P : Program) (σ : Request) : Prop where
  instant : σ.instant.Valid
  body : ∀ (f : Nat) (D : Definition) q, P.definitions[f]? = some D → q ∈ D.results → Literals q.body
  default : ∀ (f : Nat) (D : Definition) (p : Parameter) t, P.definitions[f]? = some D →
    p ∈ D.parameters → p.default = some t → Literals t
  owner : ∀ (f : Nat) (D : Definition) (p : Parameter) F e, P.definitions[f]? = some D →
    p ∈ D.parameters → p.measure = some (F, some e) → Literals e
  condition : ∀ (f : Nat) (D : Definition) (p : Parameter) c, P.definitions[f]? = some D →
    p ∈ D.parameters → c ∈ p.predicates → Literals c.condition
  provider : ∀ (f : Nat) (D : Definition) b, P.definitions[f]? = some D → b ∈ D.providers → Literals b.2
  root : ∀ t ∈ P.implicits, Literals t
  scale : ∀ F u ds (d : Nat × Term), P.unit F u = some (.dynamic ds) → d ∈ ds → Literals d.2
  given : ∀ k g offset F w scale v, σ k = some g → (∀ i, w = some i → GoodInstance i) →
    offset = σ.instant.offset → givenOut offset F w scale g = some (.value v) → Good v

theorem item_good {s : Date} (hs : s.Valid) {F : Nat} {w : Option Instance} {scale : Nat → ℚ}
    (hw : ∀ i, w = some i → GoodInstance i) : ∀ {g : GivenItem} {E : Base} {v : Value},
    ItemShape P g E → itemOut s.offset F w scale g = .value v → Good v := by
  intro g
  induction g with
  | value u =>
    intro E v h ho
    unfold itemOut at ho
    cases ho
    cases h with
    | boolean => exact .boolean
    | number h => exact .number h
    | ratio h => exact .ratio h
    | text h => exact .text h
  | magnitude n u =>
    intro E v _ ho
    unfold itemOut at ho
    obtain ⟨rfl, -, hf⟩ := inUnit_value ho
    exact .measure hf hw
  | date d written =>
    intro E v h ho
    unfold itemOut at ho
    cases ho
    cases h with | date h => exact .date (date_placed h hs)
  | time t written =>
    intro E v h ho
    unfold itemOut at ho
    cases ho
    cases h with | time h => exact .time (time_placed h hs)
  | range a b iha ihb =>
    intro E v h ho
    unfold itemOut at ho
    cases h with
    | range ha hb =>
      obtain ⟨x, y, hx, hy, ho⟩ := rangeOut_value ho
      exact ranged_good (iha ha hx) (ihb hb hy) ho

theorem limited (hP : ProgramTyped P S) (hσ : RequestTyped P S σ) : Limited P σ := by
  refine ⟨hσ.instant, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f D q hD hq
    obtain ⟨r, hr⟩ := List.mem_iff_getElem?.mp hq
    exact literals_of ((hP.definitions f D hD).results r q hr).2
  · intro f D p t hD hp ht
    obtain ⟨x, hx⟩ := List.mem_iff_getElem?.mp hp
    obtain ⟨L, -, h⟩ := ((hP.definitions f D hD).parameters x p hx).default t ht
    exact literals_of h
  · intro f D p F e hD hp he
    obtain ⟨x, hx⟩ := List.mem_iff_getElem?.mp hp
    have hf := ((hP.definitions f D hD).parameters x p hx).fits
    cases hT : (S.parameter f x).base.measured with
    | none => cases he.symm.trans (hf.plain hT)
    | some m =>
      by_cases ho : ∃ π ds, m.origin = .one π ds
      · obtain ⟨π, ds, ho⟩ := ho
        obtain ⟨ω, hω, hπ, -⟩ := hf.owned m π ds hT ho
        cases he.symm.trans hω
        exact literals_path hπ
      · cases he.symm.trans (hf.unowned m hT fun π ds e => ho ⟨π, ds, e⟩)
  · intro f D p c hD hp hc
    obtain ⟨x, hx⟩ := List.mem_iff_getElem?.mp hp
    exact literals_of (((hP.definitions f D hD).parameters x p hx).predicates c hc)
  · intro f D b hD hb
    obtain ⟨-, -, L, -, h⟩ := (hP.definitions f D hD).providers b hb
    exact literals_of h
  · intro t ht
    obtain ⟨g, hg⟩ := List.mem_iff_getElem?.mp ht
    obtain ⟨-, -, L, -, h⟩ := hP.implicits g t hg
    exact literals_of h
  · intro F u ds d hu hd
    obtain ⟨-, -, h⟩ := hP.units F u _ hu
    obtain ⟨-, L, -, h⟩ := h d hd
    exact literals_of h
  · intro k g offset F w scale v hg hw ho h
    subst ho
    obtain ⟨T, hT⟩ := hσ.constrained k (by rw [hg]; simp)
    have hs : g ≠ .invalid := by
      rintro rfl
      cases h
    cases shaped hσ hg hT hs with
    | item hi => exact item_good hσ.instant hw hi (Option.some.inj h)
    | list _ _ _ hi =>
      obtain ⟨vs, e, rfl⟩ := listOf_value (Option.some.inj h)
      refine .list fun ℓ hℓ => ?_
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hℓ
      have hm : Outcome.value u ∈ vs.map Outcome.value := List.mem_map.mpr ⟨u, hu, rfl⟩
      rw [← e] at hm
      obtain ⟨x, hx, hxu⟩ := List.mem_map.mp hm
      exact .ready (item_good hσ.instant hw (hi x hx) hxu)
    | rows => cases h

/-! ## Values within the limits -/

theorem good_inst {Φ : Frame} {i : Instance} (h : GoodFrame Φ) (hi : Φ.inst = some i) :
    GoodInstance i := by
  cases h with
  | root => cases hi
  | mk h _ => cases hi; exact h
  | provider h _ => cases hi; exact h

theorem good_frame {i : Instance} (h : GoodInstance i) : GoodFrame i.frame :=
  .mk h fun ℓ hℓ => by cases hℓ

theorem good_bound {Φ : Frame} {k : Nat} {ℓ : Thunk} (h : GoodFrame Φ) (hk : Φ.bound[k]? = some ℓ) :
    GoodThunk ℓ := by
  have hm := List.mem_of_getElem? hk
  cases h with
  | root => cases hm
  | mk _ hb => exact hb ℓ hm
  | provider _ hb => exact hb ℓ hm

theorem good_extend {Φ : Frame} {ℓ : Thunk} (h : GoodFrame Φ) (hℓ : GoodThunk ℓ) :
    GoodFrame (Φ.extend ℓ) := by
  cases h with
  | root => exact .root
  | mk hi hb =>
    refine .mk hi fun x hx => ?_
    rcases List.mem_append.mp hx with hx | hx
    · exact hb x hx
    · rw [List.mem_singleton.mp hx]
      exact hℓ
  | provider hi hb =>
    refine .provider hi fun x hx => ?_
    rcases List.mem_append.mp hx with hx | hx
    · exact hb x hx
    · rw [List.mem_singleton.mp hx]
      exact hℓ

theorem good_argument {i : Instance} {x : Nat} {Φ : Frame} {t : Term} (hi : GoodInstance i)
    (ha : i.argument x = some (Φ, t)) : GoodFrame Φ ∧ Literals t := by
  have hi' := hi
  cases hi with
  | root => cases ha
  | row => cases ha
  | applied hΦ hl =>
    simp only [Instance.argument, Option.map_eq_some_iff] at ha
    obtain ⟨⟨y, literal, s⟩, hs, e⟩ := ha
    have hm := List.mem_of_find?_eq_some hs
    have hp := literals_part (s := s) hl
      (List.mem_append_left _ (List.mem_map.mpr ⟨_, hm, rfl⟩))
    cases literal with
    | true => cases e; exact ⟨good_frame hi', hp⟩
    | false => cases e; exact ⟨hΦ, hp⟩

/-- A binding of what is within the limits. -/
def GoodBinding (b : Option (Frame × Term)) : Prop :=
  ∀ Φ t, b = some (Φ, t) → GoodFrame Φ ∧ Literals t

theorem good_binding_none : GoodBinding none := fun _ _ e => by cases e

theorem good_provider (hL : Limited P σ) {i : Instance} {g : Nat} {t : Term} (hi : GoodInstance i)
    (h : P.provider i g = some t) : GoodBinding (some (.provider i [], t)) := by
  simp only [Program.provider, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨D, hD, b, hb, h⟩ := h
  cases h
  intro Φ t e
  cases e
  exact ⟨.provider hi (fun ℓ hℓ => (by cases hℓ)),
    hL.provider _ D b hD (List.mem_of_find?_eq_some hb)⟩

theorem good_passed {Φ : Frame} {f n g : Nat} {arguments : List (Nat × Bool × Term)}
    {providers : List (Nat × Term)} {b : Nat × Term} (hΦ : GoodFrame Φ)
    (hl : Literals (.apply f n arguments providers))
    (hb : providers.find? (fun b => decide (b.1 = g)) = some b) : GoodBinding (some (Φ, b.2)) := by
  intro Φ' t e
  cases e
  exact ⟨hΦ, literals_part hl (List.mem_append_right _
    (List.mem_map.mpr ⟨b, List.mem_of_find?_eq_some hb, rfl⟩))⟩

theorem good_received (hL : Limited P σ) (g : Nat) : ∀ i : Instance, GoodInstance i →
    GoodBinding (i.received P g)
  | .root _, _ => by unfold Instance.received; exact good_binding_none
  | .row i l j d, h => by
    have hi : GoodInstance i := by cases h; assumption
    unfold Instance.received
    split
    · rename_i e he
      exact good_provider hL hi he
    · exact good_received hL g i hi
  | .applied .root f n arguments providers, h => by
    unfold Instance.received
    cases h with
    | applied hΦ hl =>
      split
      · rename_i b hb
        exact good_passed hΦ hl hb
      · exact good_binding_none
  | .applied (.mk i ρ) f n arguments providers, h => by
    unfold Instance.received
    cases h with
    | applied hΦ hl =>
      split
      · rename_i b hb
        exact good_passed hΦ hl hb
      · have hi := good_inst hΦ rfl
        simp only
        split
        · rename_i e he
          exact good_provider hL hi he
        · exact good_received hL g i hi
  | .applied (.provider i ρ) f n arguments providers, h => by
    unfold Instance.received
    cases h with
    | applied hΦ hl =>
      split
      · rename_i b hb
        exact good_passed hΦ hl hb
      · exact good_received hL g i (good_inst hΦ rfl)

theorem good_binding (hL : Limited P σ) {Φ : Frame} (h : GoodFrame Φ) (g : Nat) :
    GoodBinding (Φ.binding P g) := by
  cases Φ with
  | root => unfold Frame.binding; exact good_binding_none
  | mk i ρ =>
    have hi := good_inst h rfl
    cases he : P.provider i g with
    | some e =>
      simp only [Frame.binding, he]
      exact good_provider hL hi he
    | none =>
      simp only [Frame.binding, he]
      exact good_received hL g i hi
  | provider i ρ =>
    unfold Frame.binding
    exact good_received hL g i (good_inst h rfl)

/-- The outcome of a term is within the limits. -/
def GoodTerm (Φ : Frame) (t : Term) (o : Outcome) : Prop :=
  GoodFrame Φ → Literals t → GoodOutcome o

/-- The outcomes that a walk reads are within the limits. -/
def GoodWalk (es : List (Frame × Term)) (os : List Outcome) : Prop :=
  (∀ x ∈ es, GoodFrame x.1 ∧ Literals x.2) → ∀ o ∈ os, GoodOutcome o

/-- What a thunk is forced to is within the limits. -/
def GoodForce (ℓ : Thunk) (o : Outcome) : Prop := GoodThunk ℓ → GoodOutcome o

/-- What is found is within the limits. -/
def GoodFind (es : List (Frame × Term × Thunk)) (o : Outcome) : Prop :=
  (∀ x ∈ es, GoodThunk x.2.2) → GoodOutcome o

/-- What gives a parameter its outcome is within the limits. -/
def GoodGift (P : Program) (i : Instance) (p : Parameter) (o : Outcome) : Prop :=
  GoodInstance i → (∃ D, P.definitionOf i = some D ∧ p ∈ D.parameters) → GoodOutcome o

/-- What is chosen is within the limits. -/
def GoodChoice (Φ : Frame) (bs : List (Term × Term)) (d : Term) (o : Outcome) : Prop :=
  GoodFrame Φ → Literals d → (∀ b ∈ bs, Literals b.2) → GoodOutcome o

/-- An owner is within the limits. -/
def GoodOwner (Φ : Frame) (ω : Option Term) (x : Owner) : Prop :=
  GoodFrame Φ → (∀ e, ω = some e → Literals e) → ∀ w, x = .of (some w) → GoodInstance w

theorem walk_operands {Φ : Frame} {t : Term} {es : List Term} {os : List Outcome} {vs : List Value}
    (hΦ : GoodFrame Φ) (ht : Literals t) (hs : ∀ e ∈ es, e ∈ t.parts)
    (h : GoodWalk (es.map fun e => (Φ, e)) os) (e : os = vs.map .value) : ∀ v ∈ vs, Good v := by
  intro v hv
  refine h (fun x hx => ?_) (.value v) (e ▸ List.mem_map.mpr ⟨v, hv, rfl⟩) v rfl
  obtain ⟨s, hm, rfl⟩ := List.mem_map.mp hx
  exact ⟨hΦ, literals_part ht (hs s hm)⟩

theorem walk_bodies {Φ : Frame} {b : Term} {ls : List Thunk} {os : List Outcome} {vs : List Value}
    (hΦ : GoodFrame Φ) (hb : Literals b) (hl : ∀ ℓ ∈ ls, GoodThunk ℓ)
    (h : GoodWalk (ls.map fun ℓ => (Φ.extend ℓ, b)) os) (e : os = vs.map .value) :
    ∀ v ∈ vs, Good v := by
  intro v hv
  refine h (fun x hx => ?_) (.value v) (e ▸ List.mem_map.mpr ⟨v, hv, rfl⟩) v rfl
  obtain ⟨ℓ, hm, rfl⟩ := List.mem_map.mp hx
  exact ⟨good_extend hΦ (hl ℓ hm), hb⟩

theorem owner_good {Φ : Frame} {t : Term} {ω : Option Term} {w : Option Instance} (hΦ : GoodFrame Φ)
    (ht : Literals t) (hs : ∀ e ∈ ω.toList, e ∈ t.parts) (h : GoodOwner Φ ω (.of w)) :
    ∀ i, w = some i → GoodInstance i := by
  rintro i rfl
  exact h hΦ (fun e he => literals_part ht (hs e (by simp [he]))) i rfl

/-- A term has a value within the limits, in a frame of what is. -/
theorem good (hL : Limited P σ) {Φ : Frame} {t : Term} {o : Outcome} (h : Evaluates P σ Φ t o) :
    GoodTerm Φ t o := by
  apply @Evaluates.rec P σ
    (fun Φ t o _ => GoodTerm Φ t o)
    (fun Φ ω x _ => GoodOwner Φ ω x)
    (fun _ _ _ _ _ _ => True)
    (fun ℓ o _ => GoodForce ℓ o)
    (fun es o _ => GoodFind es o)
    (fun i _ p _ o _ => GoodGift P i p o)
    (fun _ _ _ _ _ _ => True)
    (fun _ _ _ _ _ _ => True)
    (fun es os _ => GoodWalk es os)
    (fun _ _ _ _ => True)
    (fun Φ bs d o _ => GoodChoice Φ bs d o)
  case t => exact h
  case boolean =>
    intros
    intro _ _ v e; cases e; exact .boolean
  case number =>
    intros
    intro _ ht v e; cases e; exact .number (ht _ .self)
  case ratio =>
    intros
    intro _ ht v e; cases e; exact .ratio (ht _ .self)
  case text =>
    intros
    intro _ ht v e; cases e; exact .text (ht _ .self)
  case date =>
    intros
    intro _ ht v e; cases e; exact .date (date_placed (ht _ .self) hL.instant)
  case time =>
    intros
    intro _ ht v e; cases e; exact .time (time_placed (ht _ .self) hL.instant)
  case «instant» =>
    intros
    intro _ _ v e; cases e; exact .date hL.instant
  case binder =>
    intros
    rename_i hk _ ih
    exact fun hΦ _ => ih (good_bound hΦ hk)
  case parameter =>
    intros
    rename_i hi hD hp _ hR ih _
    intro hΦ _ v e
    subst e
    exact ih (good_inst hΦ hi) ⟨_, hD, List.mem_of_getElem? hp⟩ v (refines_value hR)
  case result =>
    intros
    rename_i hi hD hq _ ih
    exact fun hΦ _ => ih (good_frame (good_inst hΦ hi)) (hL.body _ _ _ hD (List.mem_of_getElem? hq))
  case primitive =>
    intros
    rename_i hs ih
    intro hΦ ht v e
    subst e
    obtain ⟨vs, hvs, hv⟩ := strict_value hs
    exact applied_good (walk_operands hΦ ht (fun _ h => h) ih hvs) hv
  case junction =>
    intros
    rename_i hj _
    intro _ _ v e
    subst e
    exact boolean_good (junction_boolean hj)
  case choose =>
    intros
    rename_i ih
    intro hΦ ht
    refine ih hΦ (literals_part ht (by simp [Term.parts])) fun b m => ?_
    exact literals_part ht (List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨b, List.mem_reverse.mp m, by simp⟩))
  case veto =>
    intros
    exact fun _ _ => good_veto
  case isValue =>
    intros
    intro _ _ v e; cases e; exact .boolean
  case isVeto =>
    intros
    intro _ _ v e; cases e; exact .boolean
  case isWaits =>
    intros
    exact fun _ _ => good_waits
  case self =>
    intros
    rename_i hi
    intro hΦ _ v e; cases e; exact .instance (good_inst hΦ hi)
  case project =>
    intros
    rename_i hD hs _ ih1 ih2
    intro hΦ ht
    have hi := good_instance (ih1 hΦ (literals_part ht (by simp [Term.parts])) _ rfl)
    refine ih2 (good_frame hi) ?_
    rcases field_cases hs with ⟨x, p, rfl, -⟩ | ⟨r, q, rfl, -⟩
    · exact literals_path (π := ⟨.parameter x, []⟩) rfl
    · exact literals_path (π := ⟨.result r, []⟩) rfl
  case noInstance =>
    intros
    rename_i hn _
    exact fun _ _ => good_without hn
  case apply =>
    intros
    intro hΦ ht v e; cases e; exact .instance (.applied hΦ ht)
  case implicit =>
    intros
    rename_i hb _ ih
    intro hΦ _
    obtain ⟨h1, h2⟩ := good_binding hL hΦ _ _ _ hb
    exact ih h1 h2
  case rootBinding =>
    intros
    rename_i ht _ ih
    exact fun _ _ => ih .root (hL.root _ (List.mem_of_getElem? ht))
  case list =>
    intros
    intro hΦ ht v e
    cases e
    refine .list fun ℓ hℓ => ?_
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hℓ
    exact .term hΦ (literals_part ht hs)
  case noList =>
    intros
    rename_i hn _
    exact fun _ _ => good_without hn
  case map =>
    intros
    rename_i ih
    intro hΦ ht v e
    cases e
    have hl := good_list (ih hΦ (literals_part ht (by simp [Term.parts])) _ rfl)
    refine .list fun ℓ' hℓ' => ?_
    obtain ⟨ℓ, hℓ, rfl⟩ := List.mem_map.mp hℓ'
    exact .term (good_extend hΦ (hl ℓ hℓ)) (literals_part ht (by simp [Term.parts]))
  case collect =>
    intros
    rename_i hs ih1 ih2
    intro hΦ ht v e
    subst e
    obtain ⟨vs, hvs, hv⟩ := strict_value hs
    have hl := good_list (ih1 hΦ (literals_part ht (by simp [Term.parts])) _ rfl)
    exact collect_good hl
      (walk_bodies hΦ (literals_part ht (by simp [Term.parts])) hl ih2 hvs) hv
  case find =>
    intros
    rename_i ih1 ih2
    intro hΦ ht
    have hl := good_list (ih1 hΦ (literals_part ht (by simp [Term.parts])) _ rfl)
    refine ih2 fun x hx => ?_
    obtain ⟨ℓ, hℓ, rfl⟩ := List.mem_map.mp hx
    exact hl ℓ hℓ
  case quantifier =>
    intros
    rename_i hj _ _
    intro _ _ v e
    subst e
    exact boolean_good (junction_boolean hj)
  case noEnd =>
    intros
    rename_i hn _
    exact fun _ _ => good_without hn
  case «end» =>
    intros
    rename_i hℓ _ ih1 ih2
    intro hΦ ht
    have hl := good_list (ih1 hΦ (literals_part ht (by simp [Term.parts])) _ rfl)
    refine ih2 (hl _ ?_)
    split at hℓ
    · exact List.mem_of_getLast? hℓ
    · exact List.mem_of_head? hℓ
  case empty =>
    intros
    exact fun _ _ => good_veto
  case quantity =>
    intros
    rename_i hs ih _
    intro hΦ ht v e
    subst e
    obtain ⟨scale, hv⟩ := scaled_value hs
    obtain ⟨rfl, -, hf⟩ := inUnit_value (Option.some.inj hv)
    exact .measure hf (owner_good hΦ ht (fun _ h => h) ih)
  case noQuantity =>
    intros
    rename_i ho _
    exact fun _ _ => good_without (owns_without ho)
  case magnitude =>
    intros
    rename_i hs _ _
    intro _ _ v e
    subst e
    obtain ⟨scale, hv⟩ := scaled_value hs
    obtain ⟨rfl, hf⟩ := magnitudeIn_value (Option.some.inj hv)
    exact .number hf
  case noMagnitude =>
    intros
    rename_i hn _
    exact fun _ _ => good_without hn
  case keep =>
    intros
    rename_i hs ih
    intro hΦ ht v e
    subst e
    obtain ⟨vs, hvs, hv⟩ := strict_value hs
    have hg := walk_operands hΦ ht (fun _ h => h) ih hvs
    obtain ⟨q, q', F, w, hj, rfl, ha⟩ := kept_value hv
    cases hg _ (List.mem_of_getElem? hj) with
    | measure _ hw => exact .measure (good_number (applied_good hg ha)) hw
  case fresh =>
    intros
    rename_i hs ih1 ih2
    intro hΦ ht v e
    subst e
    obtain ⟨vs, hvs, hv⟩ := strict_value hs
    have hg := walk_operands hΦ ht (fun _ h => List.mem_append_right _ h) ih2 hvs
    obtain ⟨q, ha, rfl⟩ := measured_value hv
    exact .measure (good_number (applied_good hg ha))
      (owner_good hΦ ht (fun _ h => List.mem_append_left _ h) ih1)
  case noFresh =>
    intros
    rename_i ho _
    exact fun _ _ => good_without (owns_without ho)
  case total =>
    intros
    rename_i hs ih1 ih2 ih3
    intro hΦ ht v e
    subst e
    obtain ⟨vs, hvs, hv⟩ := strict_value hs
    have hl := good_list (ih1 hΦ (literals_part ht (by simp [Term.parts])) _ rfl)
    have hg := walk_bodies hΦ (literals_part ht (by simp [Term.parts])) hl ih3 hvs
    obtain ⟨q, ha, rfl⟩ := measured_value hv
    have h0 : Good (.number 0) := by
      have := amount_good (k := .number) (n := 0) (by norm_num)
      exact_mod_cast this
    exact .measure (good_number (fold_good h0 (bases_good hg) ha))
      (owner_good hΦ ht (fun _ h => List.mem_append_left _ h) ih2)
  case noAddends =>
    intros
    rename_i hn _
    exact fun _ _ => good_without hn
  case noTotal =>
    intros
    rename_i ho _ _
    exact fun _ _ => good_without (owns_without ho)
  case nobody =>
    intros
    intro _ _ w e; cases e
  case somebody =>
    intros
    rename_i ih
    intro hΦ hω w e
    cases e
    exact good_instance (ih hΦ (hω _ rfl) _ rfl)
  case unknown =>
    intros
    exact fun _ _ w e => by cases e
  case literals =>
    intros
    trivial
  case scales =>
    intros
    trivial
  case ready =>
    intros
    intro h v e
    cases e
    cases h with | ready h => exact h
  case term =>
    intros
    rename_i ih
    intro h
    cases h with | term hΦ ht => exact ih hΦ ht
  case nowhere =>
    exact fun _ => good_veto
  case here =>
    intros
    rename_i ih
    exact fun h => ih (h _ List.mem_cons_self)
  case later =>
    intros
    rename_i ih
    exact fun h => ih fun x hx => h x (List.mem_cons_of_mem _ hx)
  case stops =>
    intros
    rename_i hn _
    exact fun _ => good_without hn
  case argument =>
    intros
    rename_i ha _ ih
    intro hi _
    obtain ⟨h1, h2⟩ := good_argument hi ha
    exact ih h1 h2
  case request =>
    intros
    rename_i hg _ _ ho
    intro _ _ v e
    subst e
    exact hL.given _ _ _ _ none _ v hg (fun i h => by cases h) rfl ho
  case measures =>
    intros
    rename_i hg _ hm _ hs ih _
    rintro hi ⟨D, hD, hp⟩ v e
    subst e
    obtain ⟨scale, hv⟩ := scaled_value hs
    refine hL.given _ _ _ _ _ _ v hg ?_ rfl hv
    rintro w rfl
    refine ih (good_frame hi) (fun e he => ?_) w rfl
    subst he
    exact hL.owner _ D _ _ e hD hp hm
  case noMeasures =>
    intros
    rename_i ho _
    exact fun _ _ => good_without (owns_without ho)
  case rows =>
    intros
    intro hi _ v e
    cases e
    refine .list fun ℓ hℓ => ?_
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hℓ
    exact .ready (.instance (.row hi))
  case invalid =>
    intros
    exact fun _ _ => good_waits
  case default =>
    intros
    rename_i hd _ ih
    rintro hi ⟨D, hD, hp⟩
    exact ih (good_frame hi) (hL.default _ D _ _ hD hp hd)
  case noElements =>
    intros
    intro _ _ v e
    cases e
    exact .list fun ℓ hℓ => by cases hℓ
  case nothing =>
    intros
    exact fun _ _ => good_waits
  case without =>
    intros
    trivial
  case value =>
    intros
    trivial
  case all =>
    intros
    trivial
  case fails =>
    intros
    trivial
  case holds =>
    intros
    trivial
  case waits =>
    intros
    trivial
  case done =>
    intro _ o ho; cases ho
  case stops =>
    intros
    intro _ o ho
    rw [List.mem_singleton.mp ho]
    exact good_veto
  case goes =>
    intros
    rename_i ih1 ih2
    intro h o ho
    rcases List.mem_cons.mp ho with rfl | ho
    · exact ih1 (h _ List.mem_cons_self).1 (h _ List.mem_cons_self).2
    · exact ih2 (fun x hx => h x (List.mem_cons_of_mem _ hx)) o ho
  case waits =>
    intros
    rename_i ih
    intro h o ho
    rcases List.mem_cons.mp ho with rfl | ho
    · exact good_waits
    · exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) o ho
  case ended =>
    intros
    trivial
  case absorbs =>
    intros
    trivial
  case passes =>
    intros
    trivial
  case without =>
    intros
    trivial
  case otherwise =>
    intros
    rename_i ih
    exact fun hΦ hd _ => ih hΦ hd
  case yes =>
    intros
    rename_i ih
    exact fun hΦ _ hb => ih hΦ (hb _ List.mem_cons_self)
  case no =>
    intros
    rename_i ih
    exact fun hΦ hd hb => ih hΦ hd fun b m => hb b (List.mem_cons_of_mem _ m)
  case stops =>
    intros
    rename_i hn _
    exact fun _ _ _ => good_without hn

/-! ## Sites of what is within the limits -/

/-- A site of what is within the limits. -/
inductive GoodSite : Site → Prop
  | term {Φ t} : GoodFrame Φ → Literals t → GoodSite (.term Φ t)
  | parameter {i x} : GoodInstance i → GoodSite (.parameter i x)
  | given {i x} : GoodInstance i → GoodSite (.given i x)

theorem literals_parameter {x : Nat} : Literals (.parameter x) :=
  literals_path (π := ⟨.parameter x, []⟩) rfl

theorem good_site_value (hL : Limited P σ) {s : Site} {o : Outcome} (hs : GoodSite s)
    (h : Derives P σ s o) : GoodOutcome o := by
  cases hs with
  | term hΦ ht => exact good hL h.evaluates hΦ ht
  | parameter hi => exact good hL (h.meets (Instance.frame _) rfl) (good_frame hi) literals_parameter
  | @«given» i x hi =>
    cases h with
    | mk hr hd =>
      cases hr with
      | «given» hD hp hr =>
        cases hr with
        | plain hg _ _ ho =>
          intro v e
          exact hL.given _ _ _ _ none _ v hg (fun i h => by cases h) rfl
            (ho.trans (congrArg some e))
        | measures hg _ hm hr =>
          cases hr with
          | nobody _ hs =>
            rintro v rfl
            obtain ⟨scale, hv⟩ := sized_value hs
            exact hL.given _ _ _ _ _ _ v hg (fun i e => by cases e) rfl hv
          | somebody e' hh =>
            cases hh with
            | value hr =>
              obtain ⟨w, rfl, hs⟩ := hr
              rintro v rfl
              obtain ⟨scale, hv⟩ := sized_value hs
              refine hL.given _ _ _ _ _ _ v hg ?_ rfl hv
              rintro w' e
              cases e
              have he := (hd _ List.mem_cons_self).evaluates
              refine good_instance (good hL he (good_frame hi) ?_ _ rfl)
              exact hL.owner _ _ _ _ _ hD (List.mem_of_getElem? hp) (e' ▸ hm)
            | without hn => exact good_without hn
        | invalid => exact good_waits
        | rows =>
          intro v e
          cases e
          refine .list fun ℓ hℓ => ?_
          obtain ⟨j, -, rfl⟩ := List.mem_map.mp hℓ
          exact .ready (.instance (.row hi))
        | noElements =>
          intro v e
          cases e
          exact .list fun ℓ hℓ => by cases hℓ
        | nothing => exact good_waits

theorem good_thunk_site {Φ : Frame} {t : Term} (h : GoodThunk (.term Φ t)) :
    GoodSite (.term Φ t) := by
  cases h with | term hΦ ht => exact .term hΦ ht

theorem good_holds (hL : Limited P σ) {v : Value} {s : Site} (h : Holds P v s) :
    Good v → GoodSite s := by
  induction h with
  | element hℓ => exact fun hv => good_thunk_site (good_list hv _ hℓ)
  | item hℓ _ ih =>
    intro hv
    cases good_list hv _ hℓ with | ready h => exact ih h
  | parameter => exact fun hv => .parameter (good_instance hv)
  | result hD hq =>
    exact fun hv => .term (good_frame (good_instance hv)) (hL.body _ _ _ hD hq)

theorem good_parts {Φ : Frame} {t : Term} {es : List Term} (hΦ : GoodFrame Φ) (ht : Literals t)
    (hs : ∀ e ∈ es, e ∈ t.parts) : ∀ s ∈ es.map (fun e => Site.term Φ e), GoodSite s := by
  intro s h
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
  exact .term hΦ (literals_part ht (hs e he))

theorem good_bodies {Φ : Frame} {b : Term} {ls : List Thunk} (hΦ : GoodFrame Φ) (hb : Literals b)
    (hl : ∀ ℓ ∈ ls, GoodThunk ℓ) : ∀ s ∈ ls.map (fun ℓ => Site.term (Φ.extend ℓ) b), GoodSite s := by
  intro s h
  obtain ⟨ℓ, hℓ, rfl⟩ := List.mem_map.mp h
  exact .term (good_extend hΦ (hl ℓ hℓ)) hb

theorem good_forced {ℓ : Thunk} {o : Outcome} {rs : List Read} (h : Forced ℓ o rs)
    (hℓ : GoodThunk ℓ) : AllSites GoodSite rs := by
  cases h with
  | ready => exact allSites_nil
  | term => exact allSites_one (good_thunk_site hℓ)

theorem good_sized (hL : Limited P σ) {F : Nat} {us : List Nat} {f : (Nat → ℚ) → Option Outcome}
    {w : Option Instance} {o : Outcome} {rs : List Read} (h : Sized P F us f w o rs)
    (hw : ∀ i, w = some i → GoodInstance i) : AllSites GoodSite rs := by
  cases h with
  | literals => exact allSites_nil
  | scales h =>
    refine strictly_sites h fun s hs => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hs
    unfold Program.scaleTerms at hx
    obtain ⟨u, -, hx⟩ := List.mem_filterMap.mp hx
    split at hx
    · rename_i ds hu
      obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp hx
      exact .term (good_frame (hw _ rfl)) (hL.scale _ u ds d hu (List.mem_of_find?_eq_some hd))
    · cases hx

theorem good_owned (hL : Limited P σ) {Φ : Frame} {ω : Option Term}
    {rest : Option Instance → Outcome → List Read → Prop} {o : Outcome} {rs : List Read}
    (h : Owned Φ ω rest o rs) (hd : AllDerived P σ rs) (hΦ : GoodFrame Φ)
    (hω : ∀ e, ω = some e → Literals e)
    (hr : ∀ w rs, (∀ i, w = some i → GoodInstance i) → rest w o rs → AllDerived P σ rs →
      AllSites GoodSite rs) : AllSites GoodSite rs := by
  cases h with
  | nobody _ h => exact hr _ _ (fun i e => by cases e) h hd
  | somebody e h =>
    refine headed_sites h hd (.term hΦ (hω _ e)) ?_
    rintro v rs hD ⟨w, rfl, h⟩ hd
    have hw := good_instance (good hL hD.evaluates hΦ (hω _ e) _ rfl)
    exact hr _ _ (fun i e => by cases e; exact hw) h hd

theorem good_gives (hL : Limited P σ) {i : Instance} {D : Definition} {x : Nat} {p : Parameter}
    {f : Nat → Outcome} {o : Outcome} {rs : List Read} (hi : GoodInstance i)
    (hD : P.definitionOf i = some D) (hp : p ∈ D.parameters) (h : Gives' σ i x p f o rs) :
    AllSites GoodSite rs := by
  cases h with
  | argument ha =>
    obtain ⟨h1, h2⟩ := good_argument hi ha
    exact allSites_one (.term h1 h2)
  | request => exact allSites_one (.given hi)
  | default _ _ hd => exact allSites_one (.term (good_frame hi) (hL.default _ D p _ hD hp hd))
  | nothing => exact allSites_one (.given hi)

theorem good_refined (hL : Limited P σ) {i : Instance} {D : Definition} {p : Parameter} {v : Value}
    {f : Nat → Outcome} {o : Outcome} {rs : List Read} (hi : GoodInstance i)
    (hD : P.definitionOf i = some D) (hp : p ∈ D.parameters) (hv : Good v)
    (h : Refined i f p.predicates v o rs) : AllSites GoodSite rs := by
  cases h with
  | mk h _ =>
    refine checked_sites h fun c hc => ?_
    refine .term (.mk hi fun ℓ hℓ => ?_) (hL.condition _ D p c hD hp hc)
    rw [List.mem_singleton.mp hℓ]
    exact .ready hv

theorem good_each {Φ : Frame} {b : Term} {ls : List Thunk} {op : ListOperator} {o : Outcome}
    {rs : List Read} (h : Each' P Φ b ls op o rs) (hΦ : GoodFrame Φ) (hb : Literals b)
    (hl : ∀ ℓ ∈ ls, GoodThunk ℓ) : AllSites GoodSite rs := by
  cases h with
  | map => exact allSites_nil
  | collect _ h => exact strictly_sites h (good_bodies hΦ hb hl)
  | find h =>
    refine chosen_sites h ?_ ?_
    · rintro o rs ⟨-, rfl⟩
      exact allSites_nil
    · intro c hc
      obtain ⟨ℓ, hℓ, rfl⟩ := List.mem_map.mp hc
      have hf := good_extend hΦ (hl ℓ hℓ)
      exact ⟨.term hf hb, .term hf (literals_path (π := ⟨.binder _, []⟩) rfl)⟩
  | quantifier h => exact joined_sites h (good_bodies hΦ hb hl)

theorem good_frame_of {Φ : Frame} {t : Term} (h : GoodSite (.term Φ t)) :
    GoodFrame Φ ∧ Literals t := by
  cases h with | term hΦ ht => exact ⟨hΦ, ht⟩

theorem good_instance_of {i : Instance} {x : Nat} {s : Site} (h : GoodSite s)
    (e : s = .parameter i x ∨ s = .given i x) : GoodInstance i := by
  rcases e with rfl | rfl <;> (cases h; assumption)

/-- Every site that a site reads is of what is within the limits, as it is. -/
theorem good_reads (hL : Limited P σ) {s : Site} {o : Outcome} {rs : List Read} (hs : GoodSite s)
    (h : Rule P σ s o rs) (hd : AllDerived P σ rs) : AllSites GoodSite rs := by
  cases h with
  | boolean => exact allSites_nil
  | number => exact allSites_nil
  | ratio => exact allSites_nil
  | text => exact allSites_nil
  | date => exact allSites_nil
  | time => exact allSites_nil
  | «instant» => exact allSites_nil
  | self => exact allSites_nil
  | apply => exact allSites_nil
  | list => exact allSites_nil
  | veto => exact allSites_nil
  | binder hk h => exact good_forced h (good_bound (good_frame_of hs).1 hk)
  | read hi => exact allSites_one (.parameter (good_inst (good_frame_of hs).1 hi))
  | result hi hD hq =>
    exact allSites_one (.term (good_frame (good_inst (good_frame_of hs).1 hi))
      (hL.body _ _ _ hD (List.mem_of_getElem? hq)))
  | implicit hb =>
    obtain ⟨h1, h2⟩ := good_binding hL (good_frame_of hs).1 _ _ _ hb
    exact allSites_one (.term h1 h2)
  | rootBinding _ ht => exact allSites_one (.term .root (hL.root _ (List.mem_of_getElem? ht)))
  | parameter hD hp h _ =>
    exact good_gives hL (good_instance_of hs (.inl rfl)) hD (List.mem_of_getElem? hp) h
  | @refined _ _ _ _ _ v _ _ _ hD hp h _ hr =>
    have hi := good_instance_of hs (.inl rfl)
    have hp' := List.mem_of_getElem? hp
    have hm : AllMeet P σ _ := fun r hr => (hd r hr).meets
    have hv : Good v := by
      have hg := h.gives hD hp hm.left
      cases hg with
      | argument ha he =>
        obtain ⟨h1, h2⟩ := good_argument hi ha
        exact good hL he h1 h2 _ rfl
      | request _ hg _ _ ho => exact hL.given _ _ _ _ none _ _ hg (fun i h => by cases h) rfl ho
      | noMeasures _ _ _ _ ho => exact absurd rfl (owns_without ho _)
      | measures _ hg _ hm' ho hs =>
        obtain ⟨scale, hv⟩ := scaled_value hs
        refine hL.given _ _ _ _ _ _ _ hg ?_ rfl hv
        rintro w' rfl
        rcases owns_evaluates ho with ⟨-, e'⟩ | ⟨e', j, rfl, e2, he⟩
        · cases e'
        · cases e2
          exact good_instance (good hL he (good_frame hi) (hL.owner _ _ _ _ e' hD hp' hm') _ rfl)
      | rows =>
        refine .list fun ℓ hℓ => ?_
        obtain ⟨j, -, rfl⟩ := List.mem_map.mp hℓ
        exact .ready (.instance (.row hi))
      | default _ _ hd he => exact good hL he (good_frame hi) (hL.default _ _ _ _ hD hp' hd) _ rfl
      | noElements => exact .list fun ℓ hℓ => by cases hℓ
    intro r hmem
    rcases List.mem_append.mp hmem with hmem | hmem
    · exact good_gives hL hi hD hp' h r hmem
    · exact good_refined hL hi hD hp' hv hr r hmem
  | «given» hD hp h =>
    have hi := good_instance_of hs (.inr rfl)
    cases h with
    | plain => exact allSites_nil
    | rows => exact allSites_nil
    | noElements => exact allSites_nil
    | nothing => exact allSites_nil
    | invalid => exact allSites_nil
    | measures _ _ hm h =>
      refine good_owned hL h hd (good_frame hi) ?_ fun w rs hw hs _ => good_sized hL hs hw
      rintro e rfl
      exact hL.owner _ _ _ _ e hD (List.mem_of_getElem? hp) hm
  | project h =>
    obtain ⟨hΦ, ht⟩ := good_frame_of hs
    have he := literals_part ht (List.mem_singleton_self _)
    refine headed_sites h hd (.term hΦ he) ?_
    rintro v rs hD ⟨i, s, rfl, hs, rfl⟩ _
    have hi := good_instance (good hL hD.evaluates hΦ he _ rfl)
    refine allSites_one ?_
    unfold Program.fieldSite at hs
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
    obtain ⟨D, hD, hs⟩ := hs
    split at hs
    · cases hs
      exact .parameter hi
    · obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hs
      exact .term (good_frame hi) (hL.body _ _ _ hD (List.mem_of_find?_eq_some hq))
  | primitive h =>
    obtain ⟨hΦ, ht⟩ := good_frame_of hs
    exact strictly_sites h (good_parts hΦ ht fun _ h => h)
  | junction h =>
    obtain ⟨hΦ, ht⟩ := good_frame_of hs
    exact joined_sites h (good_parts hΦ ht fun _ h => h)
  | choose h =>
    obtain ⟨hΦ, ht⟩ := good_frame_of hs
    refine chosen_sites h ?_ ?_
    · intro o rs h
      cases h
      exact allSites_one (.term hΦ (literals_part ht (by simp [Term.parts])))
    · intro c m
      obtain ⟨b, hm, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp m)
      have hp : ∀ t ∈ [b.1, b.2], Literals t := fun t h =>
        literals_part ht (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨b, hm, h⟩))
      exact ⟨.term hΦ (hp _ (by simp)), .term hΦ (hp _ (by simp))⟩
  | probe =>
    obtain ⟨hΦ, ht⟩ := good_frame_of hs
    exact allSites_one (.term hΦ (literals_part ht (by simp [Term.parts])))
  | @each Φ op e b _ _ h =>
    obtain ⟨hΦ, ht⟩ := good_frame_of hs
    have he : Literals e := literals_part ht (by simp [Term.parts])
    refine headed_sites h hd (.term hΦ he) ?_
    rintro v rs hD ⟨ls, rfl, h⟩ _
    exact good_each h hΦ (literals_part ht (by simp [Term.parts]))
      (good_list (good hL hD.evaluates hΦ he _ rfl))
  | @«end» Φ last e _ _ h =>
    obtain ⟨hΦ, ht⟩ := good_frame_of hs
    have he : Literals e := literals_part ht (by simp [Term.parts])
    refine headed_sites h hd (.term hΦ he) ?_
    rintro v rs hD ⟨ls, rfl, h⟩ _
    have hl := good_list (good hL hD.evaluates hΦ he _ rfl)
    split at h
    · rename_i ℓ hℓ
      refine good_forced h (hl ℓ ?_)
      split at hℓ
      · exact List.mem_of_getLast? hℓ
      · exact List.mem_of_head? hℓ
    · rw [h.2]
      exact allSites_nil
  | quantity h =>
    obtain ⟨hΦ, ht⟩ := good_frame_of hs
    refine good_owned hL h hd hΦ ?_ fun w rs hw hs _ => good_sized hL hs hw
    rintro e rfl
    exact literals_part ht (by simp [Term.parts])
  | @magnitude Φ e F u _ _ h =>
    obtain ⟨hΦ, ht⟩ := good_frame_of hs
    have he : Literals e := literals_part ht (by simp [Term.parts])
    refine headed_sites h hd (.term hΦ he) ?_
    rintro v rs hD ⟨q, F', w, rfl, h⟩ _
    refine good_sized hL h ?_
    cases good hL hD.evaluates hΦ he _ rfl with | measure _ hw => exact hw
  | keep h =>
    obtain ⟨hΦ, ht⟩ := good_frame_of hs
    exact strictly_sites h (good_parts hΦ ht fun _ h => h)
  | fresh h =>
    obtain ⟨hΦ, ht⟩ := good_frame_of hs
    refine good_owned hL h hd hΦ ?_ fun w rs _ h _ => ?_
    · rintro e rfl
      exact literals_part ht (by simp [Term.parts])
    · exact strictly_sites h (good_parts hΦ ht fun _ h => List.mem_append_right _ h)
  | @total Φ F ω e b _ _ h =>
    obtain ⟨hΦ, ht⟩ := good_frame_of hs
    have he : Literals e := literals_part ht (by simp [Term.parts])
    refine headed_sites h hd (.term hΦ he) ?_
    rintro v rs hD ⟨ls, rfl, h⟩ hd'
    have hl := good_list (good hL hD.evaluates hΦ he _ rfl)
    refine good_owned hL h hd' hΦ ?_ fun w rs _ h _ => ?_
    · rintro e rfl
      exact literals_part ht (by simp [Term.parts])
    · exact strictly_sites h (good_bodies hΦ (literals_part ht (by simp [Term.parts])) hl)

theorem good_demanded (hL : Limited P σ) {s t : Site} (h : Demanded P σ s t) :
    GoodSite s → GoodSite t := by
  induction h with
  | self => exact id
  | read hr hm _ ih => exact fun hs => ih (good_reads hL hs hr.1 hr.2 _ hm)

theorem good_swept (hL : Limited P σ) {s : Site} (h : Swept P σ s) : GoodSite s := by
  induction h with
  | root hD hq => exact .term (good_frame .root) (hL.body _ _ _ hD hq)
  | holds _ hD hh ih => exact good_holds hL hh (good_site_value hL ih hD _ rfl)

theorem good_yields (hL : Limited P σ) {v u : Value} (h : Yields P σ v u) (hv : Good v) :
    u.Within := by
  cases h with
  | self => exact good_within hv
  | element hℓ hf =>
    cases good_list hv _ hℓ with
    | ready h => cases hf; exact good_within h
    | term hΦ ht => cases hf with | term he => exact good_within (good hL he hΦ ht _ rfl)

end MeaningTypes

open MeaningTypes in
/-- The outcome of a typed term has its type. -/
theorem soundness {P : Program} {S : Signature} {σ : Request} : Soundness P S σ :=
  fun hP hσ _ Γ _ T _ ht he => sound hP hσ he Γ T ht

open MeaningTypes in
/-- The outcome of a parameter has its declared type, and so has that of its request value. -/
theorem parameter_soundness {P : Program} {S : Signature} {σ : Request} :
    ParameterSoundness P S σ := by
  rintro hP hσ i x s o (rfl | rfl) hs h
  · exact parameter_outcome hP hσ hs h
  · exact given_outcome hP hσ hs h

open MeaningTypes in
/-- Every site that an evaluation reaches is typed. -/
theorem reached_typed {P : Program} {S : Signature} {σ : Request} : ReachedTyped P S σ := by
  rintro hP hσ s ⟨t, ht, h⟩
  exact demanded_typed hP hσ h (swept_typed hP hσ ht)

open MeaningTypes in
/-- Every value of a site that an evaluation reaches, and every value of an element of a list, is
within the limits. -/
theorem values_within {P : Program} {S : Signature} {σ : Request} : ValuesWithin P S σ := by
  intro hP hσ s v u hs hv hu
  obtain ⟨t, ht, hts⟩ := hs
  have hL := limited hP hσ
  exact good_yields hL hu (good_site_value hL (good_demanded hL hts (good_swept hL ht)) hv v rfl)

end Lemma.Meaning
