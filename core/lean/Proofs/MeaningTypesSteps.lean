import Proofs.MeaningLimits

/-! Soundness of the trusted typing of `Proofs.MeaningTrust` (`CORE.md` 4, 6 and 12, theorem 1), by
induction on the rules of the meaning, and the sites that an evaluation reaches. -/

namespace Lemma.Meaning

namespace MeaningTypes

variable {P : Program} {S : Signature} {σ : Request} {μ : Mode} {τ : ℕ∞}

/-! ## What gives a parameter its outcome -/

theorem gives_measures (hP : ProgramTyped P S) (hσ : RequestTyped P S σ) {i : Instance}
    {D : Definition} {x : Nat} {p : Parameter} {offset : Int} {g : Given} {F : Nat}
    {ω : List (Nat × Term)} {us : List Nat} {o : Outcome} (hi : InstT P S σ μ i)
    (hD : P.definitionOf i = some D) (hp : D.parameters[x]? = some p) (ha : i.argument x = none)
    (hg : σ (i.path ++ [.label p.label]) = some g) (hgi : g.Items) (hm : p.measure = some (F, ω))
    (h : Scaled P σ F (i.frame.named ω) us
      (fun scale => givenOut offset F (i.frame.named ω) scale g) o) :
    OutcomeT P S σ μ ⊤ i.frame o (S.parameter i.definition x) := by
  intro v e
  subst e
  obtain ⟨scale, hs⟩ := scaled_value h
  obtain ⟨m, hT, hF, hz⟩ := parameter_sizes hP hi hD hp hm
  refine given_typed (shaped hσ hg (constrained hi hD hp ha) ?_) (fun m' hm' => ?_) hs
  · rintro rfl
    exact hgi
  cases hT.symm.trans hm'
  exact ⟨hF, hz⟩

theorem gives_rows (hP : ProgramTyped P S) (hσ : RequestTyped P S σ) {i : Instance}
    {D : Definition} {x : Nat} {p : Parameter} {n d : Nat} (hi : InstT P S σ μ i)
    (hD : P.definitionOf i = some D) (hp : D.parameters[x]? = some p) (ha : i.argument x = none)
    (hg : σ (i.path ++ [.label p.label]) = some (.rows n)) (hd : p.rows = some d) :
    ValueT P S σ μ ⊤ i.frame (.list (i.rows p.label d n)) (S.parameter i.definition x) := by
  have hf := ((hP.definitions _ D hD).parameters x p hp).fits
  have hr := (hf.rows d).mp hd
  have hs := shaped hσ hg (constrained hi hD hp ha) (by simp)
  have hrow : ∀ j, InstT P S σ μ (.row i p.label j d) := fun j => inst_row j hi hD hp ha hr
  rcases rows_cases hr with ⟨N, e⟩ | ⟨N, e⟩
  · rw [e] at hs ⊢
    cases hs with
    | rows _ hn =>
      refine .list (by simpa [Instance.rows] using hn) fun ℓ hℓ => ?_
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hℓ
      exact .ready (fun _ _ => nofun) (.item (.instance (hrow _) (by simp [Instance.definition])))
  · rw [e] at hs ⊢
    cases hs with
    | rows _ hn =>
      refine .list (by simpa [Instance.rows] using hn) fun ℓ hℓ => ?_
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hℓ
      exact .ready (fun _ _ => nofun) (.item (.row rfl (hrow _)))

/-- A default in the scope of its definition. -/
theorem default_typed (hP : ProgramTyped P S) {i : Instance} {D : Definition} {x : Nat}
    {p : Parameter} {t : Term} (hi : InstT P S σ μ i) (hD : P.definitionOf i = some D)
    (hp : D.parameters[x]? = some p) (ht : p.default = some t) :
    TermT P S σ μ ⊤ i.frame (.of i.definition) t (S.parameter i.definition x) := by
  obtain ⟨L, -, h⟩ := ((hP.definitions _ D hD).parameters x p hp).default t ht
  exact ⟨frame_of hi rfl rfl, h, native_term (terms_default hD hp ht)⟩

theorem gives_none (hP : ProgramTyped P S) {i : Instance} {D : Definition} {x : Nat} {p : Parameter}
    (hD : P.definitionOf i = some D) (hp : D.parameters[x]? = some p) (hl : p.list = true) :
    ValueT P S σ μ ⊤ i.frame (.list []) (S.parameter i.definition x) := by
  obtain ⟨E, n, e⟩ := ((hP.definitions _ D hD).parameters x p hp).fits.list.mp hl
  rw [e]
  exact .list (Nat.zero_le _) fun ℓ hℓ => by cases hℓ

/-! ## Values of operands -/

/-- Values that terms in a frame have, of their types. -/
def Vals (P : Program) (S : Signature) (σ : Request) (μ : Mode) (τ : ℕ∞) (Φ : Frame)
    (es : List Term) (vs : List Value) : Prop :=
  List.Forall₂ (fun e v => ∀ Γ T, TermT P S σ μ τ Φ Γ e T → ValueT P S σ μ τ Φ v T) es vs

/-- Values that terms have, each in its frame, of their types in any typing. -/
def Walked (P : Program) (S : Signature) (σ : Request) (es : List (Frame × Term))
    (vs : List Value) : Prop :=
  List.Forall₂ (fun x v => ∀ μ τ Γ T, TermT P S σ μ τ x.1 Γ x.2 T → ValueT P S σ μ τ x.1 v T)
    es vs

theorem vals_two {Φ : Frame} {a b : Term} {vs : List Value} (h : Vals P S σ μ τ Φ [a, b] vs) :
    ∃ u u', vs = [u, u'] ∧ (∀ Γ T, TermT P S σ μ τ Φ Γ a T → ValueT P S σ μ τ Φ u T) ∧
      ∀ Γ T, TermT P S σ μ τ Φ Γ b T → ValueT P S σ μ τ Φ u' T := by
  cases h with | cons h h' => cases h' with | cons h' h'' => cases h''; exact ⟨_, _, rfl, h, h'⟩

theorem vals_one {Φ : Frame} {a : Term} {vs : List Value} (h : Vals P S σ μ τ Φ [a] vs) :
    ∃ u, vs = [u] ∧ ∀ Γ T, TermT P S σ μ τ Φ Γ a T → ValueT P S σ μ τ Φ u T := by
  cases h with | cons h h' => cases h'; exact ⟨_, rfl, h⟩

theorem item_of {Φ : Frame} {v : Value} {E : Base} (h : ValueT P S σ μ τ Φ v (.item E)) :
    ItemT P S σ μ τ Φ v E := by
  cases h with | item h => exact h

theorem index_of {Φ : Frame} {v : Value} {ds : Finset Nat} {parts : List KeyPart} {n : Nat}
    (h : ItemT P S σ μ τ Φ v (.index ds parts n)) : ∃ es, v = .index es := by
  cases h with | index => exact ⟨_, rfl⟩

theorem list_of {Φ : Frame} {v : Value} {E : Base} {n : Nat}
    (h : ValueT P S σ μ τ Φ v (.list E n)) :
    ∃ ls, v = .list ls ∧ ls.length ≤ n ∧ ∀ ℓ ∈ ls, ThunkT P S σ μ τ Φ ℓ (.item E) := by
  cases h with | list hl ht => exact ⟨_, rfl, hl, ht⟩

theorem vals_items {Φ : Frame} {Γ : Scope} (hf : FrameT P S σ μ τ Φ Γ) : ∀ {es : List Term}
    {Es : List Base} {vs : List Value}, HasTypes P S Γ es Es → Vals P S σ μ τ Φ es vs →
      (∀ e ∈ es, Native P Γ.definition e) → List.Forall₂ (ItemT P S σ μ τ Φ) vs Es
  | [], _, _, ht, hv, _ => by cases ht; cases hv; exact .nil
  | e :: es, _, _, ht, hv, hn => by
    cases ht with
    | cons h ht =>
      cases hv with
      | cons hu hv =>
        exact .cons (item_of (hu _ _ ⟨hf, h, hn e List.mem_cons_self⟩))
          (vals_items hf ht hv fun x hx => hn x (List.mem_cons_of_mem _ hx))

theorem types_in {Γ : Scope} : ∀ {es : List Term} {Es : List Base}, HasTypes P S Γ es Es →
    ∀ E ∈ Es, BaseIn P S Γ E
  | [], _, ht, E, hE => by cases ht; cases hE
  | _ :: es, _, ht, E, hE => by
    cases ht with
    | cons h ht =>
      rcases List.mem_cons.mp hE with rfl | hE
      · exact wellFormed (T := .item _) h
      · exact types_in ht E hE

/-- An operand of a row that takes a dimension has a plain number as its base. -/
theorem dimensioned_plain {E : Base} {d : Dimension} (h : Dimensioned P S E d) :
    E.plain = .number := by
  cases h <;> rfl

/-- A primitive has a value of its type. -/
theorem primitive_typed {Φ : Frame} {Γ : Scope} {δ : Precision} {op : Operator} {es : List Term}
    {T : Ty} {vs : List Value} {v : Value} (hf : FrameT P S σ μ τ Φ Γ)
    (hr : RuleType P S Γ (.primitive op es) T) (hn : ∀ e ∈ es, Native P Γ.definition e)
    (hv : Vals P S σ μ τ Φ es vs) (h : applied δ op vs = some (.value v)) :
    ValueT P S σ μ τ Φ v T := by
  cases hr with
  | plain _ hts ht =>
    exact .item (applied_table ((table_plain ht).symm ▸ ht) (vals_items hf hts hv hn) h)
  | measuredPlain hts row =>
    have items := vals_items hf hts hv hn
    refine .item ?_
    cases row with
    | comparison hc => exact boolean_item (deciding_applied (.inl hc) h)
    | comparisonIntermediate hc => exact boolean_item (deciding_applied (.inl hc) h)
    | product ha hb =>
      refine applied_table ?_ items h
      simp only [List.map_cons, List.map_nil, dimensioned_plain ha, dimensioned_plain hb]
      exact .product (.inl rfl)
    | quotient ha hb =>
      refine applied_table ?_ items h
      simp only [List.map_cons, List.map_nil, dimensioned_plain ha, dimensioned_plain hb]
      exact .quotient (.inl rfl) (.inl rfl)
    | reciprocal hb =>
      refine applied_table ?_ items h
      simp only [List.map_cons, List.map_nil, dimensioned_plain hb]
      exact .quotient (.inl rfl) (.inl rfl)
    | power ha =>
      refine applied_table ?_ items h
      simp only [List.map_cons, List.map_nil, dimensioned_plain ha]
      exact .power (.inl rfl) (.inl rfl)
    | shiftDuration ha =>
      refine applied_table ?_ items h
      simp only [List.map_cons, List.map_nil, dimensioned_plain ha]
      exact .shift (by simp)
    | shiftCalendar ha =>
      refine applied_table ?_ items h
      simp only [List.map_cons, List.map_nil, dimensioned_plain ha]
      exact .shift (by simp)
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

/-- The bodies of a list operator have values of their type, each in the frame of its element. -/
theorem body_items {Φ : Frame} {Γ : Scope} {ls : List Thunk} {b : Term} {E E' : Base}
    {vs : List Value} (hf : FrameT P S σ μ τ Φ Γ) (hd : Γ.definition ≠ none)
    (hw : BaseIn P S Γ E) (hl : ∀ ℓ ∈ ls, ThunkT P S σ μ τ Φ ℓ (.item E))
    (hb : HasType P S (Γ.bind E) b (.item E')) (hn : Native P Γ.definition b)
    (hv : Walked P S σ (ls.map fun ℓ => (Φ.extend ℓ, b)) vs) :
    vs.length = ls.length ∧ ∀ u ∈ vs, ∃ τ' Φ', ItemT P S σ μ τ' Φ' u E' := by
  unfold Walked at hv
  rw [List.forall₂_map_left_iff] at hv
  refine ⟨hv.length_eq.symm, ?_⟩
  induction hv with
  | nil => intro u hu; cases hu
  | cons h _ ih =>
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact ⟨_, _, item_of (h _ _ _ _
        ⟨frame_extend hf hd hw (hl _ List.mem_cons_self), hb, hn⟩)⟩
    · exact ih (fun ℓ hℓ => hl ℓ (List.mem_cons_of_mem _ hℓ)) u hu

theorem collect_typed {Φ : Frame} {Γ : Scope} {δ : Precision} {op : ListOperator} {e b : Term}
    {T : Ty} {ls : List Thunk} {vs : List Value} {v : Value} (hf : FrameT P S σ μ τ Φ Γ)
    (hr : RuleType P S Γ (.each op e b) T)
    (hn : Native P Γ.definition (.each op e b))
    (ho : op = .filter ∨ (∃ d, op = .sort d) ∨ (∃ k, op = .sum k) ∨
      (∃ k, op = .product k) ∨ op = .unique ∨ op = .index)
    (hl : ∀ Γ T, TermT P S σ μ τ Φ Γ e T → ValueT P S σ μ τ Φ (.list ls) T)
    (hv : Walked P S σ (ls.map fun ℓ => (Φ.extend ℓ, b)) vs)
    (h : collect δ op ls vs = some (.value v)) : ValueT P S σ μ τ Φ v T := by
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
      obtain ⟨-, hu⟩ := body_items hf hd (wellFormed he).1 ht hb hnb hv
      refine .item (sum_item (fun u m => ?_) h)
      obtain ⟨_, _, hu⟩ := hu u m
      exact item_moves hu .scalar
  | product hd he hb =>
    cases hl _ _ ⟨hf, he, hne⟩ with
    | list _ ht =>
      obtain ⟨-, hu⟩ := body_items hf hd (wellFormed he).1 ht hb hnb hv
      simp only [collect] at h
      split at h
      · cases h
      · refine .item (product_item (fun u m => ?_) h)
        obtain ⟨_, _, hu⟩ := hu u m
        exact item_moves hu .scalar
  | unique => exact .item (unique_item (Option.some.inj h))
  | index hd he hb =>
    cases hl _ _ ⟨hf, he, hne⟩ with
    | list hn ht =>
      obtain ⟨hlen, hu⟩ := body_items hf hd (wellFormed he).1 ht hb hnb hv
      refine .item (index_item (Φ := Φ) (fun u m => ?_) (hlen.trans_le hn) (Option.some.inj h))
      obtain ⟨_, _, hu⟩ := hu u m
      exact item_moves hu (.index (Finset.Subset.refl _))

/-- An origin of the body of a list operator, with that of the element escaped, in the frame of the
operator. -/
theorem escape_moves {Φ : Frame} {Γ : Scope} {E : Base}
    (hl : Φ.bound.length = Γ.binders.length) (ℓ : Thunk) {o : Origin}
    (h : ∀ π ds, o = .one π ds → RootIn P (Γ.bind E) π.root) :
    OriginMovesT P σ (deeper μ τ Γ.binders.length) τ (Φ.extend ℓ) Φ o
      (o.escape Γ.binders.length) := by
  cases o with
  | none => exact .none
  | several => exact .several
  | one π ds =>
    unfold Origin.escape
    simp only
    split
    · exact .several
    · rename_i hk
      have below : ∀ k, π.root = .binder k → k < Γ.binders.length := by
        intro k hr
        have hin := h π ds rfl
        rw [hr] at hin hk
        simp only [RootIn, Scope.bind, List.length_append, List.length_singleton] at hin
        have hne : k ≠ Γ.binders.length := fun e => hk (by rw [e])
        omega
      refine .one (Finset.Subset.refl _) fun trusted => ⟨?_,
        path_like (extend_inst Φ ℓ) fun k hr => extend_bound Φ ℓ (hl ▸ below k hr)⟩
      cases μ with
      | strict => exact fun k hr => lt_min (trusted k hr) (by exact_mod_cast below k hr)
      | «scoped» => exact trusts_top _
      | tidy => exact trusts_top _

/-- The elements of a map. -/
theorem map_typed {Φ : Frame} {Γ : Scope} {ls : List Thunk} {b : Term} {E E' : Base} {n : Nat}
    (hf : FrameT P S σ μ τ Φ Γ) (hd : Γ.definition ≠ none) (hw : BaseIn P S Γ E)
    (hl : ValueT P S σ μ τ Φ (.list ls) (.list E n))
    (hb : HasType P S (Γ.bind E) b (.item E')) (hn : Native P Γ.definition b) :
    ValueT P S σ μ τ Φ (.list (ls.map fun ℓ => .term (Φ.extend ℓ) b))
      (.list (E'.mapOrigin (Origin.escape Γ.binders.length)) n) := by
  cases hl with
  | list hlen ht =>
    refine .list (by simpa using hlen) fun ℓ' hℓ' => ?_
    obtain ⟨ℓ, hℓ, rfl⟩ := List.mem_map.mp hℓ'
    refine .term (frame_extend hf hd hw (ht ℓ hℓ)) hb hn (.item ?_)
    have formed : BaseIn P S (Γ.bind E) E' := wellFormed hb
    have origins : ∀ o : Origin, (∀ π ds, o = .one π ds → Mentions E' π) →
        OriginMovesT P σ (deeper μ τ Γ.binders.length) τ (Φ.extend ℓ) Φ o
          (o.escape Γ.binders.length) :=
      fun o h => escape_moves (frame_bound hf) ℓ fun π ds e => mentions_root formed (h π ds e)
    have measures : ∀ m, E'.measured = some m →
        MeasureMovesT P σ (deeper μ τ Γ.binders.length) τ (Φ.extend ℓ) Φ m
          { m with origins := fun G => (m.origins G).escape Γ.binders.length } :=
      fun m e => ⟨rfl, Finset.Subset.refl _, fun G =>
        origins _ fun _ ds h => .inl ⟨m, G, ds, e, h⟩⟩
    cases E' with
    | boolean => exact .boolean
    | scalar => exact .scalar
    | measure m => exact .measure (measures m rfl)
    | range R =>
      cases R with
      | scalar => exact .rangeScalar
      | measure m => exact .rangeMeasure (measures m rfl)
    | inst => exact .inst (Finset.Subset.refl _)
    | row => exact .row (extend_inst Φ ℓ)
    | index => exact .index (Finset.Subset.refl _)
    | intermediate d O =>
      exact .intermediate fun G => origins _ fun _ ds h => .inr ⟨d, O, G, ds, rfl, h⟩

/-! ## Soundness -/

theorem of_rule {Φ : Frame} {t : Term} {o : Outcome} (h : ∀ μ τ Γ T v, o = .value v →
    FrameT P S σ μ τ Φ Γ → RuleType P S Γ t T → WellFormed P S Γ T → Native P Γ.definition t →
      ValueT P S σ μ τ Φ v T) : Agrees P S σ Φ t o := by
  intro μ τ Γ T ht v e
  cases ht.typed with
  | fits hr hw hf hw' =>
    exact value_fits (h μ τ Γ _ v e ht.frame hr hw ht.native) hf (grounded (base_in hw'))

/-- The walks of terms give values of their types. -/
def WalksTyped (P : Program) (S : Signature) (σ : Request) (es : List (Frame × Term))
    (os : List Outcome) : Prop :=
  ∀ vs : List Value, os = vs.map .value → Walked P S σ es vs

theorem walks_vals {Φ : Frame} {es : List Term} {os : List Outcome} {vs : List Value}
    (h : WalksTyped P S σ (es.map fun e => (Φ, e)) os) (e : os = vs.map .value) :
    Vals P S σ μ τ Φ es vs := by
  have := h vs e
  unfold Walked at this
  rw [List.forall₂_map_left_iff] at this
  exact this.imp fun _ _ h => h μ τ

/-- A typed thunk has an outcome of its type. -/
def ForcesTyped (P : Program) (S : Signature) (σ : Request) (ℓ : Thunk) (o : Outcome) : Prop :=
  ∀ μ τ Φ T, ThunkT P S σ μ τ Φ ℓ T → OutcomeT P S σ μ τ Φ o T

/-- What is found among typed elements has their type. -/
def FindsTyped (P : Program) (S : Signature) (σ : Request) (es : List (Frame × Term × Thunk))
    (o : Outcome) : Prop :=
  ∀ μ τ Φ T, (∀ x ∈ es, ThunkT P S σ μ τ Φ x.2.2 T) → OutcomeT P S σ μ τ Φ o T

/-- What gives a parameter its outcome has the type of the parameter. -/
def GivesTyped (P : Program) (S : Signature) (σ : Request) (i : Instance) (x : Nat) (p : Parameter)
    (o : Outcome) : Prop :=
  ∀ μ D, InstT P S σ μ i → P.definitionOf i = some D → D.parameters[x]? = some p →
    OutcomeT P S σ μ ⊤ i.frame o (S.parameter i.definition x)

/-- What is chosen of typed terms has their type. -/
def ChoosesTyped (P : Program) (S : Signature) (σ : Request) (Φ : Frame) (bs : List (Term × Term))
    (d : Term) (o : Outcome) : Prop :=
  ∀ μ τ Γ T, TermT P S σ μ τ Φ Γ d T → (∀ b ∈ bs, TermT P S σ μ τ Φ Γ b.2 T) →
    OutcomeT P S σ μ τ Φ o T

/-- The outcome of a typed term has its type. -/
theorem sound (hP : ProgramTyped P S) (hσ : RequestTyped P S σ) {Φ : Frame} {t : Term} {o : Outcome}
    (h : Evaluates P σ Φ t o) : Agrees P S σ Φ t o := by
  apply @Evaluates.rec P σ
    (fun Φ t o _ => Agrees P S σ Φ t o)
    (fun _ _ _ _ _ _ => True)
    (fun _ _ _ => True)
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
    refine of_rule fun μ τ Γ T v e hf hr hw hn => ?_
    cases e; cases hr; exact .item .boolean
  case number =>
    intros
    refine of_rule fun μ τ Γ T v e hf hr hw hn => ?_
    cases e; cases hr; exact .item .number
  case ratio =>
    intros
    refine of_rule fun μ τ Γ T v e hf hr hw hn => ?_
    cases e; cases hr; exact .item .ratio
  case text =>
    intros
    refine of_rule fun μ τ Γ T v e hf hr hw hn => ?_
    cases e; cases hr; exact .item .text
  case date =>
    intros
    refine of_rule fun μ τ Γ T v e hf hr hw hn => ?_
    cases e; cases hr; exact .item .date
  case time =>
    intros
    refine of_rule fun μ τ Γ T v e hf hr hw hn => ?_
    cases e; cases hr; exact .item .time
  case «instant» =>
    intros
    refine of_rule fun μ τ Γ T v e hf hr hw hn => ?_
    cases e; cases hr; exact .item .date
  case binder =>
    intros
    rename_i hk _ ih
    refine of_rule fun μ τ Γ T v e hf hr hw hn => ?_
    cases hr with | binder hT _ => exact ih _ _ _ _ (frame_binder hf hk hT) v e
  case parameter =>
    intros
    rename_i hi hD hp _ hR ih _
    refine of_rule fun μ τ Γ T v e hf hr hw hn => ?_
    subst e
    obtain ⟨ht, hd⟩ := frame_inst' hf hi
    cases hr with
    | parameter hd' _ _ _ =>
      cases hd.symm.trans hd'
      have := ih μ _ ht hD hp v (refines_value hR)
      exact value_moves this
        (moves_inst ((hP.definitions _ _ hD).parameters _ _ hp).wellFormed hi.symm)
  case result =>
    intros
    rename_i hi hD hq _ ih
    refine of_rule fun μ τ Γ T v e hf hr hw hn => ?_
    obtain ⟨ht, hd⟩ := frame_inst' hf hi
    cases hr with
    | result hd' _ _ _ =>
      cases hd.symm.trans hd'
      obtain ⟨hwf, hT⟩ := body_typed hP ht hD hq
      exact value_moves (ih _ _ _ _ hT v e) (moves_inst hwf hi.symm)
  case primitive =>
    intros
    rename_i hs ih
    refine of_rule fun μ τ Γ T v e hf hr hw hn => ?_
    subst e
    obtain ⟨vs, hvs, hv⟩ := strict_value hs
    exact primitive_typed hf hr (fun e he => native_part hn he) (walks_vals ih hvs) hv
  case junction =>
    intros
    rename_i hj _
    refine of_rule fun μ τ Γ T v e hf hr hw hn => ?_
    subst e
    cases hr with | junction => exact .item (boolean_item (junction_boolean hj))
  case choose =>
    intros
    rename_i ih
    refine of_rule fun μ τ Γ T v e hf hr hw hn => ?_
    cases hr with
    | choose _ hd _ hb =>
      refine ih μ τ Γ T ⟨hf, hd, native_part hn (by simp [Term.parts])⟩ (fun b m => ?_) v e
      have m := List.mem_reverse.mp m
      exact ⟨hf, hb b m, native_part hn (List.mem_cons_of_mem _
        (List.mem_flatMap.mpr ⟨b, m, by simp⟩))⟩
  case veto =>
    intros
    exact fun _ _ Γ T ht v e => by cases e
  case isValue =>
    intros
    refine of_rule fun μ τ Γ T v e hf hr hw hn => ?_
    cases e; cases hr; exact .item .boolean
  case isVeto =>
    intros
    refine of_rule fun μ τ Γ T v e hf hr hw hn => ?_
    cases e; cases hr; exact .item .boolean
  case isWaits =>
    intros
    exact fun _ _ Γ T ht v e => by cases e
  case self =>
    intros
    rename_i hi
    refine of_rule fun μ τ Γ T v e hf hr hw hn => ?_
    cases e
    obtain ⟨ht, hd⟩ := frame_inst' hf hi
    cases hr with
    | self hd' =>
      cases hd.symm.trans hd'
      exact .item (.instance ht (Finset.mem_singleton_self _))
  case project =>
    intros
    rename_i Φ t label i D s o he hD hs _ ih1 ih2
    refine of_rule fun μ τ Γ T v e hf hr hw hn => ?_
    have hne : Native P Γ.definition t := native_part hn (by simp [Term.parts])
    -- The field, of the definition of the instance.
    have key : InstT P S σ μ i → FieldFits P S i.definition label t T →
        ValueT P S σ μ τ Φ v T := by
      intro hi hfit
      obtain ⟨D', T', s', hD', hT, hs', hfits, hwf⟩ := field_exists hP hfit
      cases hD.symm.trans hD'
      cases hs.symm.trans hs'
      have hv := ih2 _ _ _ _ (field_typed hP hi hD hs hT) v e
      have hp : ∀ ρ, t.path = some ρ → Evaluates P σ Φ ρ.term (.value (.instance i)) := by
        intro ρ hρ
        rwa [← path_spells hρ]
      exact value_fits (value_lift hP hD hp hwf hv) hfits (grounded (base_in hw))
    cases hr with
    | project ht hfit _ =>
      obtain ⟨j, e, hi, hd⟩ := instance_of (item_of (ih1 _ _ _ _ ⟨hf, ht, hne⟩ _ rfl))
      cases e
      exact key hi (hfit _ hd)
    | projectRow ht hfit _ =>
      cases item_of (ih1 _ _ _ _ ⟨hf, ht, hne⟩ _ rfl) with
      | row _ hi => exact key hi hfit
  case noInstance =>
    intros
    rename_i hn _
    exact fun _ _ Γ T ht v e => absurd e (hn v)
  case apply =>
    intros
    refine of_rule fun μ τ Γ T v e hf hr hw hn => ?_
    cases e
    have ht : HasType P S Γ _ T := .fits hr hw (fits_refl T) hw
    have hr' := hr
    cases hr' with
    | apply => exact .item (.instance (inst_applied hf ht hn) (Finset.mem_singleton_self _))
  case implicit =>
    intros
    rename_i hb _ ih
    refine of_rule fun μ τ Γ T v e hf hr hw hn => ?_
    cases hr with
    | implicit hg _ =>
      obtain ⟨_, Γ', -, ht⟩ := (bindings hP hf _).2 _ _ hb
      have implicit := hP.implicits _ _ (List.getElem?_eq_getElem hg)
      exact value_moves (ih _ _ _ _ ht v e) (moves_free implicit.1 implicit.2.2.1)
  case rootBinding =>
    intros
    rename_i ht _ ih
    refine of_rule fun μ τ Γ T v e hf hr hw hn => ?_
    cases hr with
    | implicit hg _ =>
      obtain ⟨hfree, -, hType, L, -, hT⟩ := hP.implicits _ _ ht
      exact value_moves
        (ih μ ⊤ .root _ ⟨.root, hT, native_term (List.mem_of_getElem? ht)⟩ v e)
        (moves_free hfree hType)
  case list =>
    intros
    refine of_rule fun μ τ Γ T v e hf hr hw hn => ?_
    cases e
    cases hr with
    | list ht =>
      refine .list (by simp) fun ℓ hℓ => ?_
      obtain ⟨t, hm, rfl⟩ := List.mem_map.mp hℓ
      exact .term hf (ht t hm) (native_part hn hm) (moves_refl _ _)
  case noList =>
    intros
    rename_i hn _
    exact fun _ _ Γ T ht v e => absurd e (hn v)
  case map =>
    intros
    rename_i ih
    refine of_rule fun μ τ Γ T v e hf hr hw hn => ?_
    cases e
    cases hr with
    | map hd he hb =>
      exact map_typed hf hd (wellFormed he).1
        (ih _ _ _ _ ⟨hf, he, native_part hn (by simp [Term.parts])⟩ _ rfl) hb
        (native_part hn (by simp [Term.parts]))
  case collect =>
    intros
    rename_i ho _ _ hs ih1 ih2
    refine of_rule fun μ τ Γ T v e hf hr hw hn => ?_
    subst e
    obtain ⟨vs, hvs, hv⟩ := strict_value hs
    exact collect_typed hf hr hn ho (fun Γ T ht => ih1 μ τ Γ T ht _ rfl) (ih2 vs hvs) hv
  case find =>
    intros
    rename_i ih1 ih2
    refine of_rule fun μ τ Γ T v e hf hr hw hn => ?_
    cases hr with
    | find hd he hb =>
      refine ih2 _ _ _ _ (fun x hx => ?_) v e
      obtain ⟨ℓ, hℓ, rfl⟩ := List.mem_map.mp hx
      cases ih1 _ _ _ _ ⟨hf, he, native_part hn (by simp [Term.parts])⟩ _ rfl with
      | list _ ht => exact ht ℓ hℓ
  case quantifier =>
    intros
    rename_i hj _ _
    refine of_rule fun μ τ Γ T v e hf hr hw hn => ?_
    subst e
    cases hr with | quantifier => exact .item (boolean_item (junction_boolean hj))
  case noEnd =>
    intros
    rename_i hn _
    exact fun _ _ Γ T ht v e => absurd e (hn v)
  case «end» =>
    intros
    rename_i hl _ ih1 ih2
    refine of_rule fun μ τ Γ T v e hf hr hw hn => ?_
    cases hr with
    | «end» he =>
      cases ih1 _ _ _ _ ⟨hf, he, native_part hn (by simp [Term.parts])⟩ _ rfl with
      | list _ ht =>
        refine ih2 _ _ _ _ (ht _ ?_) v e
        split at hl
        · exact List.mem_of_getLast? hl
        · exact List.mem_of_head? hl
  case empty =>
    intros
    exact fun _ _ Γ T ht v e => by cases e
  case quantity =>
    intros
    rename_i hs _
    refine of_rule fun μ τ Γ T v e hf hr hw hn => ?_
    subst e
    obtain ⟨scale, hv⟩ := scaled_value hs
    obtain ⟨_, hv⟩ := onScale_value (Option.some.inj hv)
    obtain ⟨rfl, -, -⟩ := inUnit_value hv
    exact quantity_sizes hf hr hw _
  case magnitude =>
    intros
    rename_i hs _ _
    refine of_rule fun μ τ Γ T v e hf hr hw hn => ?_
    subst e
    obtain ⟨scale, hv⟩ := scaled_value hs
    obtain ⟨_, hv⟩ := onScale_value (Option.some.inj hv)
    obtain ⟨rfl, -⟩ := magnitudeIn_value hv
    cases hr with
    | magnitude => exact .item .number
    | magnitudeIntermediate => exact .item .number
  case noMagnitude =>
    intros
    rename_i hn _
    exact fun _ _ Γ T ht v e => absurd e (hn v)
  case measured =>
    intros
    rename_i hs ih
    refine of_rule fun μ τ Γ T v e hf hr hw hn => ?_
    subst e
    obtain ⟨vs, hvs, hv⟩ := strict_value hs
    cases hr with
    | measured hts _ ho named =>
      have items := vals_items hf hts (walks_vals ih hvs)
        fun e he => native_part hn (List.mem_append_right _ he)
      exact .item (wrapped_item hf items ho named hw hv)
  case total =>
    intros
    rename_i hs _ _
    refine of_rule fun μ τ Γ T v e hf hr hw hn => ?_
    subst e
    obtain ⟨vs, -, hv⟩ := strict_value hs
    cases hr with
    | total _ _ _ ho named => exact .item (summed_item hf ho named hw hv)
  case noAddends =>
    intros
    rename_i hn _
    exact fun _ _ Γ T ht v e => absurd e (hn v)
  case unowned =>
    intros
    trivial
  case scales =>
    intros
    trivial
  case done =>
    trivial
  case stops =>
    intros
    trivial
  case goes =>
    intros
    trivial
  case waits =>
    intros
    trivial
  case ready =>
    intros
    intro _ _ Φ T ht v e
    cases e
    cases ht with | ready _ h => exact h
  case term =>
    intros
    rename_i he ih
    intro μ _ Φ T ht v e
    cases ht with
    | term hf hT hn hm => exact value_moves (ih _ _ _ _ ⟨hf, hT, hn⟩ v e) hm
    | veto => subst e; cases he
  case nowhere =>
    intro _ _ Φ T ht v e; cases e
  case here =>
    intros
    rename_i ih
    exact fun μ τ Φ T ht => ih μ τ Φ T (ht _ List.mem_cons_self)
  case later =>
    intros
    rename_i ih
    exact fun μ τ Φ T ht => ih μ τ Φ T fun x hx => ht x (List.mem_cons_of_mem _ hx)
  case stops =>
    intros
    rename_i hn _
    exact fun _ _ Φ T ht v e => absurd e (hn v)
  case argument =>
    intros
    rename_i ha he ih
    exact fun _ D hi hD hp => gives_argument hP hi ha he ih
  case request =>
    intros
    rename_i ha hg hm _ ho
    exact fun _ D hi hD hp => gives_request hP hσ hi hD hp ha hg hm ho
  case measures =>
    intros
    rename_i ha hg hgi hm hs _
    exact fun _ D hi hD hp => gives_measures hP hσ hi hD hp ha hg hgi hm hs
  case rows =>
    intros
    rename_i ha hg hd _
    intro _ D hi hD hp v e
    cases e
    exact gives_rows hP hσ hi hD hp ha hg hd
  case invalid =>
    intros
    exact fun _ D hi hD hp v e => by cases e
  case default =>
    intros
    rename_i ha hg hd _ ih
    exact fun _ D hi hD hp => ih _ _ _ _ (default_typed hP hi hD hp hd)
  case noElements =>
    intros
    rename_i hl
    intro _ D hi hD hp v e
    cases e
    exact gives_none hP hD hp hl
  case nothing =>
    intros
    intro _ D hi hD hp v e; cases e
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
      exact .cons (fun μ τ Γ T ht => ih1 μ τ Γ T ht _ rfl) (ih2 vs e)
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
    exact fun μ τ Γ T hd _ => ih μ τ Γ T hd
  case yes =>
    intros
    rename_i ih
    exact fun μ τ Γ T _ hb => ih μ τ Γ T (hb _ List.mem_cons_self)
  case no =>
    intros
    rename_i ih
    exact fun μ τ Γ T hd hb => ih μ τ Γ T hd fun b m => hb b (List.mem_cons_of_mem _ m)
  case stops =>
    intros
    rename_i hn _
    exact fun _ _ Γ T hd hb v e => absurd e (hn v)

/-! ## The sites that are read -/

theorem gives_typed (hP : ProgramTyped P S) (hσ : RequestTyped P S σ) {i : Instance} {x : Nat}
    {p : Parameter} {f : Nat → Outcome} {o : Outcome} (h : Gives P σ i x p f o) :
    GivesTyped P S σ i x p o := by
  intro μ D hi hD hp
  cases h with
  | argument ha he => exact gives_argument hP hi ha he (sound hP hσ he)
  | request ha hg hm _ ho => exact gives_request hP hσ hi hD hp ha hg hm ho
  | measures ha hg hgi hm hs => exact gives_measures hP hσ hi hD hp ha hg hgi hm hs
  | rows ha hg hd _ =>
    intro v e
    cases e
    exact gives_rows hP hσ hi hD hp ha hg hd
  | invalid => intro v e; cases e
  | default ha hg hd he => exact sound hP hσ he _ _ _ _ (default_typed hP hi hD hp hd)
  | noElements _ _ _ hl =>
    intro v e
    cases e
    exact gives_none hP hD hp hl
  | nothing => intro v e; cases e

theorem given_outcome (hP : ProgramTyped P S) (hσ : RequestTyped P S σ) {i : Instance} {x : Nat}
    {o : Outcome} (hs : SiteT P S σ μ (.given i x)) (h : Derives P σ (.given i x) o) :
    OutcomeT P S σ μ ⊤ i.frame o (S.parameter i.definition x) := by
  cases hs with
  | @given _ D _ hi hD hx ha =>
    have hp := List.getElem?_eq_getElem hx
    cases hk : σ (i.path ++ [.label (D.parameters[x]).label]) with
    | some g =>
      exact gives_typed hP hσ ((h.meets D _ hD hp ha).1 g hk) μ D hi hD hp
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
    {o : Outcome} (hs : SiteT P S σ μ (.parameter i x)) (h : Derives P σ (.parameter i x) o) :
    OutcomeT P S σ μ ⊤ i.frame o (S.parameter i.definition x) := by
  cases hs with
  | parameter hi hD hx =>
    exact sound hP hσ (h.meets i.frame rfl) _ _ _ _ (parameter_typed hP hi hD hx)

/-- The value of a typed site has a type. -/
theorem site_value (hP : ProgramTyped P S) (hσ : RequestTyped P S σ) {s : Site} {o : Outcome}
    {v : Value} (hs : SiteT P S σ μ s) (h : Derives P σ s o) (e : o = .value v) :
    ∃ τ Φ T, ValueT P S σ μ τ Φ v T := by
  cases s with
  | term Φ t =>
    cases hs with | term ht => exact ⟨_, _, _, sound hP hσ h.evaluates _ _ _ _ ht v e⟩
  | parameter i x => exact ⟨_, _, _, parameter_outcome hP hσ hs h v e⟩
  | «given» i x => exact ⟨_, _, _, given_outcome hP hσ hs h v e⟩

theorem site_thunk {Φ Φ' : Frame} {t : Term} {T : Ty} (h : ThunkT P S σ μ τ Φ (.term Φ' t) T) :
    SiteT P S σ μ (.term Φ' t) := by
  cases h with
  | term hf ht hn _ => exact .term ⟨hf, ht, hn⟩
  | veto hf => exact .term (veto_typed ⟨_, rfl⟩ hf)

theorem site_body (hP : ProgramTyped P S) {i : Instance} {D : Definition} {q : Result}
    (hi : InstT P S σ μ i) (hD : P.definitionOf i = some D) (hq : q ∈ D.results) :
    SiteT P S σ μ (.term i.frame q.body) := by
  obtain ⟨r, hr⟩ := List.mem_iff_getElem?.mp hq
  exact .term (body_typed hP hi hD hr).2

theorem holds_typed (hP : ProgramTyped P S) {v : Value} {s : Site} (h : Holds P v s) :
    ∀ τ Φ T, ValueT P S σ μ τ Φ v T → SiteT P S σ μ s := by
  have hinst : ∀ {i : Instance} {τ : ℕ∞} {Φ : Frame} {T : Ty},
      ValueT P S σ μ τ Φ (.instance i) T → InstT P S σ μ i := by
    intro i τ Φ T hv
    cases hv with
    | item h =>
      cases h with
      | «instance» hi _ => exact hi
      | row _ hi => exact hi
  induction h with
  | element hℓ =>
    intro τ Φ T hv
    cases hv with
    | item h => cases h
    | list _ ht => exact site_thunk (ht _ hℓ)
  | item hℓ _ ih =>
    intro τ Φ T hv
    cases hv with
    | item h => cases h
    | list _ ht => cases ht _ hℓ with | ready _ h => exact ih _ _ _ h
  | parameter hD hp =>
    exact fun _ Φ T hv => .parameter (hinst hv) hD (List.getElem?_eq_some_iff.mp hp).1
  | result hD hq => exact fun _ Φ T hv => site_body hP (hinst hv) hD hq

theorem forced_typed {ℓ : Thunk} {o : Outcome} {rs : List Read} {Φ : Frame} {T : Ty}
    (h : Forced ℓ o rs) (ht : ThunkT P S σ μ τ Φ ℓ T) : AllSites (SiteT P S σ μ) rs := by
  cases h with
  | ready => exact allSites_nil
  | term => exact allSites_one (site_thunk ht)

theorem forced_all_typed {ℓs : List Thunk} {os : List Outcome} {rs : List Read}
    (h : ForcedAll ℓs os rs) : (∀ ℓ ∈ ℓs, ∃ τ Φ T, ThunkT P S σ μ τ Φ ℓ T) →
      AllSites (SiteT P S σ μ) rs := by
  induction h with
  | done => exact fun _ => allSites_nil
  | stop hf =>
    intro hl
    obtain ⟨_, _, _, ht⟩ := hl _ List.mem_cons_self
    exact forced_typed hf ht
  | go _ hf _ ih =>
    intro hl r hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨_, _, _, ht⟩ := hl _ List.mem_cons_self
      exact forced_typed hf ht r hr
    · exact ih (fun ℓ h => hl ℓ (List.mem_cons_of_mem _ h)) r hr

/-- Every owner is a thunk of an instance. -/
def OwnersTyped (P : Program) (S : Signature) (σ : Request) (μ : Mode) (W : List (Nat × Thunk)) :
    Prop :=
  ∀ x ∈ W, ∃ τ Φ ds, ThunkT P S σ μ τ Φ x.2 (.item (.inst ds))

theorem item_owners {Φ : Frame} {q : ℚ} {X : MeasureOf} {W : List (Nat × Thunk)} {E : Base}
    (h : ItemT P S σ μ τ Φ (.measure q X W) E) : OwnersTyped P S σ μ W := by
  cases h with
  | measure _ _ _ typed => exact fun x hx => ⟨_, _, _, typed x hx⟩
  | intermediate _ _ typed => exact fun x hx => ⟨_, _, _, typed x hx⟩

/-- Every site that sizing reads is typed, when the owners are. -/
theorem sized_typed (hP : ProgramTyped P S) (hσ : RequestTyped P S σ) {F : Nat} {us : List Nat}
    {W : List (Nat × Thunk)} {f : (Nat → Except Cause ℚ) → Option Outcome} {o : Outcome}
    {rs : List Read} (h : Sized P F W us f o rs) (hd : AllDerived P σ rs)
    (hW : OwnersTyped P S σ μ W) : AllSites (SiteT P S σ μ) rs := by
  have owners : ∀ {ℓs : List Thunk}, (P.sizing F us).mapM (ownerOf W) = some ℓs →
      ∀ ℓ ∈ ℓs, ∃ τ Φ ds, ThunkT P S σ μ τ Φ ℓ (.item (.inst ds)) := by
    intro ℓs h ℓ hℓ
    obtain ⟨G, -, hG⟩ := MeaningScales.left_of (MeaningScales.of_mapM h) ℓ hℓ
    exact hW _ (ownerOf_mem hG)
  have forced : ∀ {ℓs : List Thunk} {os : List Outcome} {rs : List Read}, ForcedAll ℓs os rs →
      (P.sizing F us).mapM (ownerOf W) = some ℓs → AllSites (SiteT P S σ μ) rs :=
    fun hf hℓ => forced_all_typed hf fun ℓ h =>
      let ⟨_, _, _, ht⟩ := owners hℓ ℓ h
      ⟨_, _, _, ht⟩
  cases h with
  | unowned hℓ hf _ => exact forced hf hℓ
  | @scales _ ws ts _ _ _ hℓ hf ht hs =>
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact forced hf hℓ r hr
    have met : AllMeet P σ _ := fun r h => (hd r (List.mem_append_left _ h)).meets
    -- Every owner that is forced to an instance is a well typed one.
    have instances : ∀ w ∈ ws, InstT P S σ μ w := by
      intro w hw
      have values := MeaningScales.forced_owners hℓ (hf.forcings met)
      obtain ⟨G, -, ℓ, hG, h⟩ := MeaningScales.left_of values w hw
      obtain ⟨τ, Φ, ds, typed⟩ := hW _ (ownerOf_mem hG)
      have value : ValueT P S σ μ τ Φ (.instance w) (.item (.inst ds)) := by
        cases h with
        | ready => cases typed with | ready _ h => exact h
        | term he =>
          cases typed with
          | term hf hT hn hm =>
            exact value_moves (sound hP hσ he _ _ _ _ ⟨hf, hT, hn⟩ _ rfl) hm
          | veto => cases he
      obtain ⟨_, e, hj, -⟩ := instance_of (item_of value)
      cases e
      exact hj
    refine strictly_sites hs (fun s hs => ?_) r hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hs
    obtain ⟨y, -, hy⟩ := MeaningScales.left_of (MeaningScales.of_mapM ht) x hx
    obtain ⟨w, hw, hy⟩ := Option.bind_eq_some_iff.mp hy
    have hw : w ∈ ws := by
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hw
      exact (List.of_mem_zip (List.mem_of_find?_eq_some hz)).2
    unfold Program.scaleTerm at hy
    split at hy
    · rename_i ds hu
      obtain ⟨d, hdm, rfl⟩ := Option.map_eq_some_iff.mp hy
      have he : d.1 = w.definition := by simpa using List.find?_some hdm
      have hm := List.mem_of_find?_eq_some hdm
      obtain ⟨-, -, hds⟩ := hP.units _ _ _ hu
      obtain ⟨-, L, -, ht⟩ := hds d hm
      refine .term ⟨frame_of (instances w hw) rfl rfl, he ▸ ht, ?_⟩
      have := native_term (terms_scale hu hm)
      rwa [he] at this
    · cases hy

/-- The element of a frame that is extended by it. -/
theorem element_typed {Φ : Frame} {Γ : Scope} {E : Base} {ℓ : Thunk}
    (hf : FrameT P S σ μ τ Φ Γ) (hd : Γ.definition ≠ none) (hw : BaseIn P S Γ E)
    (hℓ : ThunkT P S σ μ τ Φ ℓ (.item E)) :
    SiteT P S σ μ (.term (Φ.extend ℓ) (.binder Φ.bound.length)) := by
  have hf' : FrameT P S σ μ (deeper μ τ Γ.binders.length) (Φ.extend ℓ)
      { Γ.bind E with reader := none } := frame_reader (frame_extend hf hd hw hℓ) hd
  have hw' : WellFormed P S { Γ.bind E with reader := none } (.item E) := base_in_bind hw
  refine .term ⟨hf', .fits (.binder (T := .item E) ?_ ?_) hw' (fits_refl _) hw',
    native_path (π := ⟨.binder _, []⟩) rfl⟩
  · rw [frame_bound hf]
    simp [Scope.bind]
  · intro r hr
    cases hr

theorem each_typed {Φ : Frame} {Γ : Scope} {E E' : Base} {b : Term} {ls : List Thunk}
    {op : ListOperator} {o : Outcome} {rs : List Read} (h : Each' P Φ b ls op o rs)
    (hf : FrameT P S σ μ τ Φ Γ) (hd : Γ.definition ≠ none) (hw : BaseIn P S Γ E)
    (hl : ∀ ℓ ∈ ls, ThunkT P S σ μ τ Φ ℓ (.item E)) (hb : HasType P S (Γ.bind E) b (.item E'))
    (hn : Native P Γ.definition b) : AllSites (SiteT P S σ μ) rs := by
  have hbody : ∀ ℓ ∈ ls, SiteT P S σ μ (.term (Φ.extend ℓ) b) :=
    fun ℓ hℓ => .term ⟨frame_extend hf hd hw (hl ℓ hℓ), hb, hn⟩
  have hbodies : ∀ s ∈ ls.map (fun ℓ => Site.term (Φ.extend ℓ) b), SiteT P S σ μ s := by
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
theorem predicate_typed (hμ : μ ≠ .strict) (hP : ProgramTyped P S) {i : Instance} {D : Definition}
    {x : Nat} {p : Parameter} {v : Value} {c : Predicate} (hi : InstT P S σ μ i)
    (hD : P.definitionOf i = some D) (hp : D.parameters[x]? = some p) (hc : c ∈ p.predicates)
    (hv : ValueT P S σ μ ⊤ i.frame v (S.parameter i.definition x)) :
    SiteT P S σ μ (.term (.mk i [.ready v]) c.condition) := by
  have hpt := (hP.definitions _ D hD).parameters x p hp
  have formed : BindersFormed P S (Scope.predicate i.definition (S.parameter i.definition x)) := by
    intro k T hk
    cases k with
    | zero =>
      cases hk
      have same : ∀ T E, BaseIn P S (.of i.definition) E →
          BaseIn P S (Scope.predicate i.definition T) E := fun T E h =>
        base_in_mono (Γ := .of i.definition) rfl (fun r hr => by
          cases r with
          | self => exact hr
          | parameter => exact hr
          | result => exact hr
          | binder k => exact absurd hr (by simp [RootIn, Scope.of])) h
      have whole := hpt.wellFormed
      generalize S.parameter i.definition x = T at whole ⊢
      cases T with
      | item => exact same _ _ whole
      | list => exact ⟨same _ _ whole.1, whole.2⟩
    | succ k => simp [Scope.predicate] at hk
  refine .term (τ := ⊤) ⟨.mk hi rfl rfl (fun k ℓ T hk hT => ?_)
    (fun e => absurd e hμ) (fun _ => ⟨rfl, formed⟩),
    hpt.predicates c hc, native_term (terms_condition hD hp hc)⟩
  cases k with
  | zero =>
    cases hk
    cases hT
    refine .ready (fun _ es e => ?_) (value_moves hv (moves_inst hpt.wellFormed rfl))
    -- A value of the type of a parameter is no index.
    rw [e] at hv
    have none := hpt.noIndex
    generalize S.parameter i.definition x = T at hv none
    cases hv with
    | item hv => cases hv with | index => exact none _ _ _ rfl
  | succ k => simp at hk

theorem refined_typed (hμ : μ ≠ .strict) (hP : ProgramTyped P S) {i : Instance} {D : Definition}
    {x : Nat} {p : Parameter} {v : Value} {f : Nat → Outcome} {o : Outcome} {rs : List Read}
    (hi : InstT P S σ μ i) (hD : P.definitionOf i = some D) (hp : D.parameters[x]? = some p)
    (hv : ValueT P S σ μ ⊤ i.frame v (S.parameter i.definition x))
    (h : Refined i f p.predicates v o rs) : AllSites (SiteT P S σ μ) rs := by
  cases h with
  | mk h _ => exact checked_sites h fun c hc => predicate_typed hμ hP hi hD hp hc hv

theorem argument_site (hP : ProgramTyped P S) {i : Instance} {x : Nat} {Φ : Frame} {t : Term}
    (hi : InstT P S σ μ i) (ha : i.argument x = some (Φ, t)) :
    SiteT P S σ μ (.term Φ t) := by
  rcases argument_typed hP hi ha with ⟨_, Γ, ht, -⟩ | ⟨hv, _, Γ, hf⟩
  · exact .term ht
  · exact .term (veto_typed hv hf)

theorem gives_sites (hP : ProgramTyped P S) {i : Instance} {D : Definition} {x : Nat}
    {p : Parameter} {f : Nat → Outcome} {o : Outcome} {rs : List Read} (hi : InstT P S σ μ i)
    (hD : P.definitionOf i = some D) (hp : D.parameters[x]? = some p)
    (h : Gives' σ i x p f o rs) : AllSites (SiteT P S σ μ) rs := by
  have hx := (List.getElem?_eq_some_iff.mp hp).1
  cases h with
  | argument ha => exact allSites_one (argument_site hP hi ha)
  | request ha _ => exact allSites_one (.given hi hD hx ha)
  | default _ _ hd => exact allSites_one (.term (default_typed hP hi hD hp hd))
  | nothing ha _ _ => exact allSites_one (.given hi hD hx ha)

theorem provides_sites (hP : ProgramTyped P S) (hσ : RequestTyped P S σ) {i : Instance}
    {D : Definition} {x : Nat} {p : Parameter} {o : Outcome} {rs : List Read}
    (hi : InstT P S σ μ i) (hD : P.definitionOf i = some D) (hp : D.parameters[x]? = some p)
    (h : Provides P σ i p o rs) (hd : AllDerived P σ rs) : AllSites (SiteT P S σ μ) rs := by
  cases h with
  | plain => exact allSites_nil
  | rows => exact allSites_nil
  | noElements => exact allSites_nil
  | nothing => exact allSites_nil
  | invalid => exact allSites_nil
  | measures _ _ hm h =>
    obtain ⟨_, -, -, hz⟩ := parameter_sizes hP hi hD hp hm
    exact sized_typed hP hσ h hd (item_owners (hz 0))

theorem field_site (hP : ProgramTyped P S) {i : Instance} {label : Nat} {s : Site}
    (hi : InstT P S σ μ i) (h : P.fieldSite i label = some s) : SiteT P S σ μ s := by
  obtain ⟨D, hD⟩ := definition_of hP hi
  simp only [Program.fieldSite, hD, Option.bind_eq_bind, Option.bind_some] at h
  split at h
  · rename_i x hx
    cases h
    exact .parameter hi hD (List.findIdx?_eq_some_iff_getElem.mp hx).1
  · obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
    exact site_body hP hi hD (List.mem_of_find?_eq_some hq)

theorem rule_of {Φ : Frame} {t : Term} (hs : SiteT P S σ μ (.term Φ t)) :
    ∃ τ Γ T, FrameT P S σ μ τ Φ Γ ∧ RuleType P S Γ t T ∧ WellFormed P S Γ T ∧
      Native P Γ.definition t := by
  cases hs with
  | term ht =>
    cases ht.typed with
    | fits hr hw _ _ => exact ⟨_, _, _, ht.frame, hr, hw, ht.native⟩

theorem parts_sites {Φ : Frame} {Γ : Scope} {es : List Term} (hf : FrameT P S σ μ τ Φ Γ)
    (ht : ∀ e ∈ es, ∃ T, HasType P S Γ e T) (hn : ∀ e ∈ es, Native P Γ.definition e) :
    ∀ s ∈ es.map (fun e => Site.term Φ e), SiteT P S σ μ s := by
  intro s hs
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hs
  obtain ⟨T, hT⟩ := ht e he
  exact .term ⟨hf, hT, hn e he⟩

/-- Every site that a typed site reads is typed. -/
theorem reads_typed (hμ : μ ≠ .strict) (hP : ProgramTyped P S) (hσ : RequestTyped P S σ)
    {s : Site} {o : Outcome}
    {rs : List Read} (hs : SiteT P S σ μ s) (h : Rule P σ s o rs) (hd : AllDerived P σ rs) :
    AllSites (SiteT P S σ μ) rs := by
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
    obtain ⟨_, Γ, T, hf, hr, hw, hn⟩ := rule_of hs
    cases hr with | binder hT _ => exact forced_typed h (frame_binder hf hk hT)
  | read hi =>
    obtain ⟨_, Γ, T, hf, hr, hw, hn⟩ := rule_of hs
    obtain ⟨ht, hd'⟩ := frame_inst' hf hi
    cases hr with
    | parameter he hD hx _ =>
      cases hd'.symm.trans he
      exact allSites_one (.parameter ht hD hx)
  | result hi hD hq =>
    obtain ⟨_, Γ, T, hf, hr, hw, hn⟩ := rule_of hs
    exact allSites_one (site_body hP (frame_inst' hf hi).1 hD (List.mem_of_getElem? hq))
  | implicit hb =>
    obtain ⟨_, Γ, T, hf, hr, hw, hn⟩ := rule_of hs
    obtain ⟨_, Γ', -, ht⟩ := (bindings hP hf _).2 _ _ hb
    exact allSites_one (.term ht)
  | rootBinding _ ht =>
    obtain ⟨-, -, -, L, -, hT⟩ := hP.implicits _ _ ht
    exact allSites_one (.term (τ := ⊤) (Γ := .root)
      ⟨.root, hT, native_term (List.mem_of_getElem? ht)⟩)
  | parameter hD hp h _ =>
    cases hs with | parameter hi _ _ => exact gives_sites hP hi hD hp h
  | refined hD hp h _ hr =>
    cases hs with
    | parameter hi _ _ =>
      have hm : AllMeet P σ _ := fun r hr => (hd r hr).meets
      have hv := gives_typed hP hσ (h.gives hD hp hm.left) _ _ hi hD hp _ rfl
      intro r hmem
      rcases List.mem_append.mp hmem with hmem | hmem
      · exact gives_sites hP hi hD hp h r hmem
      · exact refined_typed hμ hP hi hD hp hv hr r hmem
  | «given» hD hp h =>
    cases hs with | «given» hi _ _ _ => exact provides_sites hP hσ hi hD hp h hd
  | @project Φ e label _ _ h =>
    obtain ⟨_, Γ, T, hf, hr, hw, hn⟩ := rule_of hs
    have hne : Native P Γ.definition e := native_part hn (List.mem_singleton_self _)
    -- The operand is typed, and its value is a typed instance.
    have key : ∀ T', HasType P S Γ e T' →
        (∀ i, (∃ τ Φ', ValueT P S σ μ τ Φ' (.instance i) T') → InstT P S σ μ i) →
        AllSites (SiteT P S σ μ) rs := by
      intro T' hT' hi
      refine headed_sites h hd (.term ⟨hf, hT', hne⟩) ?_
      rintro v rs hD ⟨i, s, rfl, hs, rfl⟩ _
      have := sound hP hσ hD.evaluates _ _ _ _ ⟨hf, hT', hne⟩ _ rfl
      exact allSites_one (field_site hP (hi i ⟨_, _, this⟩) hs)
    cases hr with
    | project ht _ _ =>
      refine key _ ht ?_
      rintro i ⟨_, Φ', hv⟩
      obtain ⟨j, e, hj, -⟩ := instance_of (item_of hv)
      cases e
      exact hj
    | projectRow ht _ _ =>
      refine key _ ht ?_
      rintro i ⟨_, Φ', hv⟩
      cases item_of hv with | row _ hj => exact hj
  | primitive h =>
    obtain ⟨_, Γ, T, hf, hr, hw, hn⟩ := rule_of hs
    exact strictly_sites h (parts_sites hf (primitive_operands hr) fun e he => native_part hn he)
  | junction h =>
    obtain ⟨_, Γ, T, hf, hr, hw, hn⟩ := rule_of hs
    cases hr with
    | junction ht =>
      exact joined_sites h (parts_sites hf (fun e he => ⟨_, ht e he⟩) fun e he => native_part hn he)
  | choose h =>
    obtain ⟨_, Γ, T, hf, hr, hw, hn⟩ := rule_of hs
    cases hr with
    | choose _ hT hc hb =>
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
    obtain ⟨_, Γ, T, hf, hr, hw, hn⟩ := rule_of hs
    cases hr with
    | isVeto ht => exact allSites_one (.term ⟨hf, ht, native_part hn (by simp [Term.parts])⟩)
  | each h =>
    obtain ⟨_, Γ, T, hf, hr, hw, hn⟩ := rule_of hs
    obtain ⟨hdef, E, n, E', he, hb⟩ := each_operands hr
    have hte : TermT P S σ μ _ _ Γ _ _ := ⟨hf, he, native_part hn (by simp [Term.parts])⟩
    refine headed_sites h hd (.term hte) ?_
    rintro v rs hD ⟨ls, rfl, h⟩ _
    obtain ⟨ls', e', -, hl⟩ := list_of (sound hP hσ hD.evaluates _ _ _ _ hte _ rfl)
    cases e'
    exact each_typed h hf hdef (wellFormed he).1 hl hb (native_part hn (by simp [Term.parts]))
  | «end» h =>
    obtain ⟨_, Γ, T, hf, hr, hw, hn⟩ := rule_of hs
    cases hr with
    | «end» he =>
      have hte : TermT P S σ μ _ _ Γ _ _ := ⟨hf, he, native_part hn (by simp [Term.parts])⟩
      refine headed_sites h hd (.term hte) ?_
      rintro v rs hD ⟨ls, rfl, h⟩ _
      obtain ⟨ls', e', -, hl⟩ := list_of (sound hP hσ hD.evaluates _ _ _ _ hte _ rfl)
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
    obtain ⟨_, Γ, T, hf, hr, hw, hn⟩ := rule_of hs
    have value := quantity_sizes hf hr hw 0
    cases hr with
    | quantity => exact sized_typed hP hσ h hd (item_owners (item_of value))
  | @magnitude Φ e F u _ _ h =>
    obtain ⟨_, Γ, T, hf, hr, hw, hn⟩ := rule_of hs
    obtain ⟨E, he⟩ : ∃ E, HasType P S Γ e (.item E) := by
      cases hr with
      | magnitude he => exact ⟨_, he⟩
      | magnitudeIntermediate he => exact ⟨_, he⟩
    have hte : TermT P S σ μ _ Φ Γ e _ := ⟨hf, he, native_part hn (by simp [Term.parts])⟩
    refine headed_sites h hd (.term hte) ?_
    rintro v rs hD ⟨q, X, W, rfl, h⟩ hd'
    exact sized_typed hP hσ h hd'
      (item_owners (item_of (sound hP hσ hD.evaluates _ _ _ _ hte _ rfl)))
  | measured h =>
    obtain ⟨_, Γ, T, hf, hr, hw, hn⟩ := rule_of hs
    exact strictly_sites h (parts_sites hf (measured_operands hr).1 fun e m =>
      native_part hn (List.mem_append_right _ m))
  | @total Φ F η e b _ _ h =>
    obtain ⟨_, Γ, T, hf, hr, hw, hn⟩ := rule_of hs
    obtain ⟨⟨hdef, E, n, E', he, hb⟩, -⟩ := total_operands hr
    have hte : TermT P S σ μ _ Φ Γ e _ := ⟨hf, he, native_part hn (by simp [Term.parts])⟩
    have hnb : Native P Γ.definition b := native_part hn (by simp [Term.parts])
    refine headed_sites h hd (.term hte) ?_
    rintro v rs hD ⟨ls, rfl, h⟩ _
    obtain ⟨ls', e', -, hl⟩ := list_of (sound hP hσ hD.evaluates _ _ _ _ hte _ rfl)
    cases e'
    refine strictly_sites h fun s hs => ?_
    obtain ⟨ℓ, hℓ, rfl⟩ := List.mem_map.mp hs
    exact .term ⟨frame_extend hf hdef (wellFormed he).1 (hl ℓ hℓ), hb, hnb⟩

theorem demanded_typed (hμ : μ ≠ .strict) (hP : ProgramTyped P S) (hσ : RequestTyped P S σ)
    {s t : Site}
    (h : Demanded P σ s t) : SiteT P S σ μ s → SiteT P S σ μ t := by
  induction h with
  | self => exact id
  | read hr hm _ ih => exact fun hs => ih (reads_typed hμ hP hσ hs hr.1 hr.2 _ hm)

theorem swept_typed (hP : ProgramTyped P S) (hσ : RequestTyped P S σ) {s : Site}
    (h : Swept P σ s) : SiteT P S σ μ s := by
  induction h with
  | root hD hq => exact site_body hP (i := .root P.root) inst_root hD hq
  | holds _ hD hh ih =>
    obtain ⟨τ, Φ, T, hv⟩ := site_value hP hσ ih hD rfl
    exact holds_typed hP hh τ Φ T hv

end MeaningTypes

open MeaningTypes in
/-- Every site that an evaluation reaches is typed. -/
theorem reached_typed {P : Program} {S : Signature} {σ : Request} : ReachedTyped P S σ := by
  rintro hP hσ s ⟨t, ht, h⟩
  have loose : Mode.scoped ≠ Mode.strict := nofun
  have typed : SiteT P S σ .scoped s := demanded_typed loose hP hσ h (swept_typed hP hσ ht)
  cases typed with
  | term ht => exact .term ⟨frame_spec ht.frame, ht.typed, ht.native⟩
  | parameter hi hD hx => exact .parameter (inst_spec hi) hD hx
  | «given» hi hD hx ha => exact .given (inst_spec hi) hD hx ha

end Lemma.Meaning
