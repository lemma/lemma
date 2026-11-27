import Proofs.MeaningSoundness
import Proofs.MeaningStability

/-! The keys of indices (`CORE.md` 7.10; 12, theorem 6): every entry of an index that an
evaluation reaches is made by an `entry`, from values of the kinds and the families that the parts
of the type of the index give, and these are the keys that `unique` and `index` compare.

The types follow each entry from where it is made to where it is read. The `tidy` typing of the
reached sites says that no ready thunk holds an index, so that every index is the value of a
term. -/

namespace Lemma.Meaning

namespace MeaningEntries

open MeaningTypes

variable {P : Program} {S : Signature} {σ : Request}

/-! ## Types of indices -/

/-- A type that fits that of an index is that of an index with the same parts. -/
theorem fits_index {T : Ty} {ds : Finset Nat} {parts : List KeyPart} {n : Nat}
    (h : T.Fits (.item (.index ds parts n))) :
    ∃ ds' n', T = .item (.index ds' parts n') := by
  cases h with
  | item h =>
    cases h with
    | same => exact ⟨_, _, rfl⟩
    | index => exact ⟨_, _, rfl⟩

/-- So is a type that is transported to it. -/
theorem moves_index {τ' τ : ℕ∞} {Φ' Φ : Frame} {T : Ty} {ds : Finset Nat} {parts : List KeyPart}
    {n : Nat} (h : MovesT P σ τ' τ Φ' Φ T (.item (.index ds parts n))) :
    ∃ ds', T = .item (.index ds' parts n) := by
  cases h with
  | item h => cases h with | index => exact ⟨_, rfl⟩

/-- So is a type that is lifted to one that fits it. -/
theorem lift_index {D : Definition} {e : Option Path} {T : Ty} {ds : Finset Nat}
    {parts : List KeyPart} {n : Nat} (h : (T.lift D e).Fits (.item (.index ds parts n))) :
    ∃ ds' n', T = .item (.index ds' parts n') := by
  obtain ⟨ds', n', lifted⟩ := fits_index h
  cases T with
  | list => cases lifted
  | item E =>
    have lifted : E.lift D e = .index ds' parts n' := Ty.item.inj lifted
    cases E with
    | index => cases lifted; exact ⟨_, _, rfl⟩
    | range R => cases R <;> cases lifted
    | boolean => cases lifted
    | scalar => cases lifted
    | measure => cases lifted
    | inst => cases lifted
    | row => cases lifted
    | intermediate => cases lifted

/-- No parameter is of an index. -/
theorem parameter_no_index (hP : ProgramTyped P S) {f x : Nat} {D : Definition}
    (hD : P.definitions[f]? = some D) (hx : x < D.parameters.length) {ds : Finset Nat}
    {parts : List KeyPart} {n : Nat} : S.parameter f x ≠ .item (.index ds parts n) := by
  intro e
  have typed := (hP.definitions f D hD).parameters x _ (List.getElem?_eq_getElem hx)
  exact typed.noIndex ds parts n (by rw [e]; rfl)

/-! ## The values of a key -/

/-- A value of a type that is that of a part of a key holds there what the part says. -/
theorem key_value {μ : Mode} {τ : ℕ∞} {Φ : Frame} {u : Value} {E : Base} {part' : KeyPart}
    {k : Part} (h : ItemT P S σ μ τ Φ u E) (is : E.IsPart part') (key : part (base u) = some k) :
    KeyValue u part' k := by
  have scalars : ∀ {v : Value} {R : Base} {kind : KeyKind}, ItemT P S σ μ τ Φ v R →
      R.key = some kind → (∀ R', R ≠ .range R') →
      ∃ s, scalar v = some s ∧ KeyBase v kind s := by
    intro v R kind h key _
    cases h with
    | boolean => cases key; exact ⟨_, rfl, .boolean⟩
    | number => cases key; exact ⟨_, rfl, .number⟩
    | ratio => cases key; exact ⟨_, rfl, .ratio⟩
    | text => cases key; exact ⟨_, rfl, .text⟩
    | date => cases key; exact ⟨_, rfl, .date⟩
    | time => cases key; exact ⟨_, rfl, .time⟩
    | measure => cases key; exact ⟨_, rfl, .measure⟩
    | intermediate => cases key
    | range => cases key
    | «instance» => cases key
    | row => cases key
    | index => cases key
  obtain ⟨kind, ranged⟩ := part'
  cases h with
  | @range _ _ a b R ha hb =>
    obtain ⟨endKind, rfl⟩ := is
    have apart : ∀ R', EndType.base R ≠ .range R' := by cases R <;> exact fun _ => nofun
    obtain ⟨s, es, first⟩ := scalars ha endKind apart
    obtain ⟨t, et, second⟩ := scalars hb endKind apart
    change (do some (Part.range (← scalar a) (← scalar b))) = some k at key
    rw [es, et] at key
    cases key
    exact .range first second
  | boolean =>
    obtain ⟨e, rfl⟩ := is
    cases e; cases key; exact .one .boolean
  | number =>
    obtain ⟨e, rfl⟩ := is
    cases e; cases key; exact .one .number
  | ratio =>
    obtain ⟨e, rfl⟩ := is
    cases e; cases key; exact .one .ratio
  | text =>
    obtain ⟨e, rfl⟩ := is
    cases e; cases key; exact .one .text
  | date =>
    obtain ⟨e, rfl⟩ := is
    cases e; cases key; exact .one .date
  | time =>
    obtain ⟨e, rfl⟩ := is
    cases e; cases key; exact .one .time
  | measure =>
    obtain ⟨e, rfl⟩ := is
    cases e; cases key; exact .one .measure
  | intermediate => cases is.1
  | «instance» => cases is.1
  | row => cases is.1
  | index => cases is.1

theorem key_values {μ : Mode} {τ : ℕ∞} {Φ : Frame} {us : List Value} {Es : List Base}
    (typed : List.Forall₂ (ItemT P S σ μ τ Φ) us Es) :
    ∀ {parts : List KeyPart} {key : List Part}, List.Forall₂ Base.IsPart Es parts →
      (us.map base).mapM part = some key → KeyValues us parts key := by
  induction typed with
  | nil =>
    intro parts key is h
    cases is
    cases h
    exact .nil
  | cons head _ ih =>
    intro parts key is h
    cases is with
    | cons is rest =>
      rw [List.map_cons, List.mapM_cons] at h
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨k, hk, ks, hks, rfl⟩ := h
      exact .cons (key_value head is hk) (ih rest hks)

/-! ## What is read -/

/-- A choice with a value reads it of one of what it chooses among, or of what there is
otherwise. -/
theorem chosen_value {last : Outcome → List Read → Prop} {cs : List (Site × Site)} {o : Outcome}
    {rs : List Read} (h : Chosen last cs o rs) {v : Value} (e : o = .value v) :
    (∃ c ∈ cs, (⟨c.2, o⟩ : Read) ∈ rs) ∨ ∃ rs', last o rs' ∧ ∀ r ∈ rs', r ∈ rs := by
  induction h with
  | last h => exact .inr ⟨_, h, fun _ h => h⟩
  | yes => exact .inl ⟨_, List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
  | no _ ih =>
    rcases ih e with ⟨c, hc, hr⟩ | ⟨rs', hl, sub⟩
    · exact .inl ⟨c, List.mem_cons_of_mem _ hc, List.mem_cons_of_mem _ hr⟩
    · exact .inr ⟨rs', hl, fun r hr => List.mem_cons_of_mem _ (sub r hr)⟩
  | stops none => exact absurd e (none v)

/-! ## Every entry is made -/

/-- A read of a parameter is of no index. -/
theorem parameter_term {μ : Mode} {τ : ℕ∞} {Φ : Frame} {f y : Nat} (hP : ProgramTyped P S)
    {ds : Finset Nat} {parts : List KeyPart} {n : Nat}
    (h : TermT P S σ μ τ Φ (.of f) (.parameter y) (.item (.index ds parts n))) : False := by
  cases h.typed with
  | fits hr _ fits _ =>
    obtain ⟨ds', n', e⟩ := fits_index fits
    generalize hT : Ty.item (.index ds' parts n') = U at e
    subst e
    cases hr with
    | parameter defined hD hy _ =>
      cases defined
      exact parameter_no_index hP hD hy hT.symm

/-- A read of a result of an index is of a result with these parts. -/
theorem result_term {μ : Mode} {τ : ℕ∞} {Φ : Frame} {f r : Nat} {ds : Finset Nat}
    {parts : List KeyPart} {n : Nat}
    (h : TermT P S σ μ τ Φ (.of f) (.result r) (.item (.index ds parts n))) :
    ∃ ds' n', S.result f r = .item (.index ds' parts n') := by
  cases h.typed with
  | fits hr _ fits _ =>
    obtain ⟨ds', n', e⟩ := fits_index fits
    generalize hT : Ty.item (.index ds' parts n') = U at e
    subst e
    cases hr with
    | result defined _ _ _ =>
      cases defined
      exact ⟨_, _, hT.symm⟩

/-- The variable of a frame that is extended by an element. -/
theorem element_term {μ : Mode} {τ : ℕ∞} {Φ : Frame} {Γ : Scope} {E : Base} {ℓ : Thunk}
    (hf : FrameT P S σ μ τ Φ Γ) (hd : Γ.definition ≠ none) (hw : BaseIn P S Γ E)
    (hℓ : ThunkT P S σ μ τ Φ ℓ (.item E)) :
    TermT P S σ μ (deeper μ τ Γ.binders.length) (Φ.extend ℓ) { Γ.bind E with reader := none }
      (.binder Φ.bound.length) (.item E) := by
  have hf' : FrameT P S σ μ (deeper μ τ Γ.binders.length) (Φ.extend ℓ)
      { Γ.bind E with reader := none } := frame_reader (frame_extend hf hd hw hℓ) hd
  have hw' : WellFormed P S { Γ.bind E with reader := none } (.item E) := base_in_bind hw
  refine ⟨hf', .fits (.binder (T := .item E) ?_ ?_) hw' (fits_refl _) hw',
    native_path (π := ⟨.binder _, []⟩) rfl⟩
  · rw [frame_bound hf]
    simp [Scope.bind]
  · intro r hr
    cases hr

/-- Every entry of an index of a term of a `tidy` site, of any type that the term has in a frame, is
made for the site from values that the parts of this type give. -/
theorem made (hP : ProgramTyped P S) (hσ : RequestTyped P S σ) {s : Site} {o : Outcome}
    (h : Derives P σ s o) : SiteT P S σ .tidy s → ∀ Φ t, s = .term Φ t →
    ∀ τ Γ ds parts n, TermT P S σ .scoped τ Φ Γ t (.item (.index ds parts n)) →
    ∀ es, o = .value (.index es) → ∀ x ∈ es, MadeFor P σ s parts x := by
  induction h with
  | @mk s o rs rule derived ih =>
    rintro tidy Φ t rfl τ Γ ds parts n typed es e x hx
    have whole : Reads P σ (.term Φ t) o rs := ⟨rule, derived⟩
    have tidyReads := reads_typed (show Mode.tidy ≠ .strict from nofun) hP hσ tidy rule derived
    -- What is made for a term that is read is made for the site.
    have through : ∀ (Φ' : Frame) (t' : Term) (o' : Outcome),
        (⟨.term Φ' t', o'⟩ : Read) ∈ rs → ∀ τ' Γ' ds' n',
        TermT P S σ .scoped τ' Φ' Γ' t' (.item (.index ds' parts n')) →
        ∀ es', o' = .value (.index es') → x ∈ es' → MadeFor P σ (.term Φ t) parts x := by
      intro Φ' t' o' read τ' Γ' ds' n' typed' es' value mem
      obtain ⟨Φ'', a, as, vs, demanded, rest⟩ :=
        ih _ read (tidyReads _ read) Φ' t' rfl τ' Γ' ds' parts n' typed' es' value x mem
      exact ⟨Φ'', a, as, vs, .read whole read demanded, rest⟩
    obtain ⟨T', hr, fits⟩ : ∃ T', RuleType P S Γ t T' ∧ T'.Fits (.item (.index ds parts n)) := by
      cases typed.typed with
      | fits hr _ fits _ => exact ⟨_, hr, fits⟩
    obtain ⟨ds₀, n₀, rfl⟩ := fits_index fits
    have frame := typed.frame
    have native : ∀ s ∈ t.parts, Native P Γ.definition s :=
      fun s hs => native_part typed.native hs
    generalize ho : o = out at rule
    cases rule with
    | boolean => cases ho.symm.trans e
    | number => cases ho.symm.trans e
    | ratio => cases ho.symm.trans e
    | text => cases ho.symm.trans e
    | date => cases ho.symm.trans e
    | time => cases ho.symm.trans e
    | «instant» => cases ho.symm.trans e
    | self => cases ho.symm.trans e
    | apply => cases ho.symm.trans e
    | list => cases ho.symm.trans e
    | veto => cases ho.symm.trans e
    | probe => cases hr
    | @binder _ k ℓ _ _ bound forced =>
      have found : Γ.binders[k]? = some (.item (.index ds₀ parts n₀)) := by
        generalize hT : Ty.item (.index ds₀ parts n₀) = U at hr
        cases hr with
        | binder found _ => exact found
      subst ho
      cases forced with
      | ready =>
        cases e
        -- A `tidy` frame binds no ready index.
        obtain ⟨_, Γ', _, tidyFrame, hr', -, -⟩ := rule_of tidy
        cases hr' with
        | binder found' _ =>
          cases frame_binder tidyFrame bound found' with
          | ready clean _ => exact absurd rfl (clean rfl es)
      | term =>
        have thunk := frame_binder frame bound found
        cases thunk with
        | term frame' typed' native' moves =>
          obtain ⟨_, rfl⟩ := moves_index moves
          exact through _ _ _ List.mem_cons_self _ _ _ _ ⟨frame', typed', native'⟩ es e hx
        | veto _ =>
          have evaluated := (derived _ List.mem_cons_self).evaluates
          rw [e] at evaluated
          cases evaluated
    | @read _ i y _ _ =>
      generalize hT : Ty.item (.index ds₀ parts n₀) = U at hr
      cases hr with
      | parameter _ hD hy _ => exact absurd hT.symm (parameter_no_index hP hD hy)
    | @result _ i D r q _ inst hD hq =>
      obtain ⟨instanced, defined⟩ := frame_inst' frame inst
      have declared : S.result i.definition r = .item (.index ds₀ parts n₀) := by
        generalize hT : Ty.item (.index ds₀ parts n₀) = U at hr ⊢
        cases hr with
        | result defined' _ _ _ =>
          cases defined.symm.trans defined'
          rfl
      have body := (body_typed hP instanced hD hq).2
      rw [declared] at body
      subst ho
      exact through _ _ _ List.mem_cons_self _ _ _ _ body es e hx
    | @implicit _ Φ' g t' _ binding =>
      have declared : S.implicit g = .item (.index ds₀ parts n₀) := by
        generalize hT : Ty.item (.index ds₀ parts n₀) = U at hr ⊢
        cases hr with
        | implicit => rfl
      obtain ⟨_, _, -, bound⟩ := (bindings hP frame g).2 _ _ binding
      rw [declared] at bound
      subst ho
      exact through _ _ _ List.mem_cons_self _ _ _ _ bound es e hx
    | @rootBinding _ g t' _ _ root =>
      have declared : S.implicit g = .item (.index ds₀ parts n₀) := by
        generalize hT : Ty.item (.index ds₀ parts n₀) = U at hr ⊢
        cases hr with
        | implicit => rfl
      obtain ⟨-, -, -, L, -, ranked⟩ := hP.implicits _ _ root
      rw [declared] at ranked
      have bound : TermT P S σ .scoped ⊤ .root _ t' (.item (.index ds₀ parts n₀)) :=
        ⟨.root, ranked, native_term (List.mem_of_getElem? root)⟩
      subst ho
      exact through _ _ _ List.mem_cons_self _ _ _ _ bound es e hx
    | @project _ operand label _ _ headed =>
      subst ho
      cases headed with
      | without none => exact absurd e (none _)
      | value rest =>
        obtain ⟨i, s, rfl, field, rfl⟩ := rest
        have evaluated := (derived _ List.mem_cons_self).evaluates
        have part : Native P Γ.definition operand := native _ (List.mem_singleton_self _)
        -- The operand is a typed instance, and the field fits in its definition.
        obtain ⟨instanced, fitting⟩ : InstT P S σ .scoped i ∧
            FieldFits P S i.definition label operand (.item (.index ds₀ parts n₀)) := by
          generalize hT : Ty.item (.index ds₀ parts n₀) = U at hr
          cases hr with
          | project ht all _ =>
            have value := sound hP hσ evaluated _ _ _ _ ⟨frame, ht, part⟩ _ rfl
            obtain ⟨j, same, instanced, among⟩ := instance_of (item_of value)
            cases same
            exact ⟨instanced, all _ among⟩
          | projectRow ht one _ =>
            have value := sound hP hσ evaluated _ _ _ _ ⟨frame, ht, part⟩ _ rfl
            cases item_of value with
            | row _ instanced => exact ⟨instanced, one⟩
        obtain ⟨D, T'', body, hD, declared, defined, fits', -⟩ := field_exists hP fitting
        obtain ⟨ds', n', rfl⟩ := lift_index fits'
        have hD' : P.definitionOf i = some D := hD
        have typedField := field_typed hP instanced hD' defined declared
        rcases field_cases defined with ⟨y, p, rfl, -⟩ | ⟨r, q, rfl, hq⟩
        · exact (parameter_term hP typedField).elim
        · have site : s = .term i.frame q.body := by
            unfold Program.fieldSite at field
            rw [hD'] at field
            simp only [Option.bind_eq_bind, Option.bind_some] at field
            unfold Definition.field at defined
            cases hy : D.parameters.findIdx? (·.label = label) with
            | some y => rw [hy] at defined; cases defined
            | none =>
              rw [hy] at field defined
              simp only [Option.map_eq_some_iff] at field defined
              obtain ⟨q', hq', rfl⟩ := field
              obtain ⟨r', hr', same⟩ := find_index hq'
              obtain ⟨r'', hr'', er⟩ := defined
              cases er
              cases hr'.symm.trans hr''
              cases same.symm.trans hq
              rfl
          subst site
          have body := (body_typed hP instanced hD' hq).2
          obtain ⟨_, _, declared'⟩ := result_term typedField
          rw [declared'] at body
          exact through _ _ _ (List.mem_cons_of_mem _ List.mem_cons_self) _ _ _ _ body es e hx
    | @primitive _ op args _ _ strictly =>
      generalize hT : Ty.item (.index ds₀ parts n₀) = U at hr
      cases hr with
      | plain _ _ table => cases hT; cases table
      | measuredPlain _ row => cases hT; cases row
      | range => cases hT
      | @lower _ _ R => cases R <;> cases hT
      | @upper _ _ R => cases R <;> cases hT
      | member => cases hT
      | memberMeasure => cases hT
      | append => cases hT
      | top => cases hT
      | lookup => cases hT
      | @entry _ a as ds' Es parts' ha hts is =>
        cases hT
        subst ho
        have meets : AllMeet P σ rs := fun r hr => (derived r hr).meets
        obtain ⟨os, walks, strict⟩ :=
          strictly.walks (es := (a :: as).map fun e => (Φ, e)) (by simp) meets
        rw [e] at strict
        obtain ⟨values, rfl, applied'⟩ := strict_value strict
        have evaluated := MeaningScales.walked_values walks
        rw [List.forall₂_map_left_iff] at evaluated
        cases evaluated with
        | @cons _ u _ us head tail =>
          have operand := item_of (sound hP hσ head _ _ _ _
            ⟨frame, ha, native _ List.mem_cons_self⟩ _ rfl)
          obtain ⟨i, rfl, -, -⟩ := instance_of operand
          have items := vals_items frame hts
            (tail.imp fun _ _ h Γ T ht => sound hP hσ h _ _ Γ T ht _ rfl)
            fun y hy => native _ (List.mem_cons_of_mem _ hy)
          change apply P.precision .entry (.instance i :: us.map base) = _ at applied'
          rw [apply_entry] at applied'
          obtain ⟨key, keyed, made⟩ := Option.map_eq_some_iff.mp applied'
          have one : es = [(i, key)] := by
            unfold entryOut at made
            split at made <;> cases made
            rfl
          subst one
          cases List.mem_singleton.mp hx
          refine ⟨Φ, a, as, us, .self, ?_, head, tail, key_values items is keyed⟩
          have applies : Rule P σ (.term Φ (.primitive .entry (a :: as)))
              (.value (.index [(i, key)])) rs := e ▸ .primitive strictly
          exact .mk applies derived
    | junction => cases hr
    | @choose _ d branches _ _ chosen =>
      generalize hT : Ty.item (.index ds₀ parts n₀) = U at hr
      cases hr with
      | choose _ otherwise _ all =>
        subst hT ho
        rcases chosen_value chosen e with ⟨c, hc, read⟩ | ⟨rs', last, sub⟩
        · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hc)
          refine through _ _ _ read _ _ _ _ ⟨frame, all b hb, native _ ?_⟩ es e hx
          exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨b, hb, by simp⟩)
        · cases last
          exact through _ _ _ (sub _ List.mem_cons_self) _ _ _ _
            ⟨frame, otherwise, native _ (by simp [Term.parts])⟩ es e hx
    | @each _ op list b _ _ headed =>
      subst ho
      cases headed with
      | without none => exact absurd e (none _)
      | value rest =>
        obtain ⟨ls, rfl, each⟩ := rest
        have evaluated := (derived _ List.mem_cons_self).evaluates
        have ne : Native P Γ.definition list := native _ (by simp [Term.parts])
        have nb : Native P Γ.definition b := native _ (by simp [Term.parts])
        generalize hT : Ty.item (.index ds₀ parts n₀) = U at hr
        cases hr with
        | map => cases hT
        | filter => cases hT
        | quantifier => cases hT
        | sort => cases hT
        | sortMeasure => cases hT
        | sum => cases hT
        | product => cases hT
        | unique => cases hT
        | @find _ _ _ E m defined he _ =>
          cases hT
          obtain ⟨ls', same, -, elements⟩ :=
            list_of (sound hP hσ evaluated _ _ _ _ ⟨frame, he, ne⟩ _ rfl)
          cases same
          cases each with
          | collect ops _ => simp at ops
          | find chosen =>
            rcases chosen_value chosen e with ⟨c, hc, read⟩ | ⟨rs', ⟨last, -⟩, -⟩
            · obtain ⟨ℓ, hℓ, rfl⟩ := List.mem_map.mp hc
              have element := element_term frame defined (wellFormed he).1 (elements ℓ hℓ)
              exact through _ _ _ (List.mem_cons_of_mem _ read) _ _ _ _ element es e hx
            · cases last.symm.trans e
        | @index _ _ _ E m ds' parts' defined he hb =>
          cases hT
          obtain ⟨ls', same, -, elements⟩ :=
            list_of (sound hP hσ evaluated _ _ _ _ ⟨frame, he, ne⟩ _ rfl)
          cases same
          cases each with
          | collect _ strictly =>
            cases strictly with
            | mk walk strict =>
              rw [e] at strict
              obtain ⟨values, outs, collected⟩ := strict_value strict
              have collected : indexOut values = .value (.index es) :=
                Option.some.inj collected
              have flat : es = values.flatMap entries := by
                unfold indexOut at collected
                split at collected
                · split at collected <;> cases collected
                  rfl
                · cases collected
              rw [flat] at hx
              obtain ⟨v, hv, mem⟩ := List.mem_flatMap.mp hx
              have : Outcome.value v ∈ outcomes _ := outs ▸ List.mem_map_of_mem hv
              obtain ⟨⟨site, out⟩, read, same⟩ := List.mem_map.mp this
              obtain ⟨ℓ, hℓ, rfl⟩ := List.mem_map.mp (MeaningScales.walk_reads walk _ read)
              dsimp only at same
              subst same
              cases v with
              | index entries' =>
                exact through _ _ _ (List.mem_cons_of_mem _ read) _ _ _ _
                  ⟨frame_extend frame defined (wellFormed he).1 (elements ℓ hℓ), hb, nb⟩
                  entries' rfl mem
              | _ => cases mem
    | @«end» _ last list _ _ headed =>
      subst ho
      cases headed with
      | without none => exact absurd e (none _)
      | value rest =>
        obtain ⟨ls, rfl, forced⟩ := rest
        have evaluated := (derived _ List.mem_cons_self).evaluates
        have ne : Native P Γ.definition list := native _ (by simp [Term.parts])
        generalize hT : Ty.item (.index ds₀ parts n₀) = U at hr
        cases hr with
        | @«end» _ _ _ E m he =>
          cases hT
          obtain ⟨ls', same, -, elements⟩ :=
            list_of (sound hP hσ evaluated _ _ _ _ ⟨frame, he, ne⟩ _ rfl)
          cases same
          split at forced
          swap
          · cases forced.1.symm.trans e
          rename_i ℓ found
          have member : ℓ ∈ ls := by
            split at found
            · exact List.mem_of_getLast? found
            · exact List.mem_of_head? found
          cases forced with
          | ready =>
            cases e
            -- A `tidy` list has no ready element that is an index.
            have site := tidyReads _ List.mem_cons_self
            cases site with
            | term ht =>
              have value := sound hP hσ evaluated _ _ _ _ ht _ rfl
              cases value with
              | item item => cases item
              | list _ thunks =>
                cases thunks _ member with
                | ready clean _ => exact absurd rfl (clean rfl es)
          | term =>
            cases elements _ member with
            | term frame' typed' native' moves =>
              obtain ⟨_, rfl⟩ := moves_index moves
              exact through _ _ _ (List.mem_cons_of_mem _ List.mem_cons_self) _ _ _ _
                ⟨frame', typed', native'⟩ es e hx
            | veto _ =>
              have evaluated := (derived _ (List.mem_cons_of_mem _ List.mem_cons_self)).evaluates
              rw [e] at evaluated
              cases evaluated
    | quantity => cases hr
    | magnitude => cases hr
    | @measured _ _ _ X =>
      generalize hT : Ty.item (.index ds₀ parts n₀) = U at hr
      cases hr
      cases X <;> cases hT
    | total => cases hr

end MeaningEntries

open MeaningTypes MeaningEntries

variable {P : Program} {S : Signature} {σ : Request}

/-- Every entry of an index that a term of a reached site has as its value is made for that site,
from values of the kinds and the families that the parts of its type give. -/
theorem entries_made : EntriesMade P S σ := by
  intro hP hσ Φ Γ t ds parts n es reached ht derived x hx
  obtain ⟨root, swept, demanded⟩ := reached
  have tidy : SiteT P S σ .tidy (.term Φ t) :=
    demanded_typed (show Mode.tidy ≠ .strict from nofun) hP hσ demanded (swept_typed hP hσ swept)
  exact made hP hσ derived tidy Φ t rfl _ Γ ds parts n
    ⟨frame_scoped ht.frame, ht.typed, ht.native⟩ es rfl x hx

/-- The keys that `unique` and `index` compare are those of the entries of the values of the body,
each made from values of the families that the parts of the type of the body give. -/
theorem keys_compared : KeysCompared P S σ := by
  intro hP hσ Φ Γ op e b T v ops reached ht derived
  have ne : Native P Γ.definition e := native_part ht.native (by simp [Term.parts])
  have nb : Native P Γ.definition b := native_part ht.native (by simp [Term.parts])
  have frame := frame_scoped ht.frame
  -- The rule of `unique` or `index`.
  obtain ⟨defined, E, n, ds, parts, he, hb⟩ : Γ.definition ≠ none ∧ ∃ E n ds parts,
      HasType P S Γ e (.list E n) ∧ HasType P S (Γ.bind E) b (.item (.index ds parts 1)) := by
    cases ht.typed with
    | fits hr _ _ _ =>
      rcases ops with rfl | rfl
      · cases hr with
        | unique defined he hb => exact ⟨defined, _, _, _, _, he, hb⟩
      · cases hr with
        | index defined he hb => exact ⟨defined, _, _, _, _, he, hb⟩
  cases derived with
  | @mk _ _ rs rule derived =>
    have whole : Reads P σ (.term Φ (.each op e b)) (.value v) rs := ⟨rule, derived⟩
    cases rule with
    | each headed =>
      cases headed with
      | without none => exact absurd rfl (none v)
      | @value u _ rs' rest =>
        obtain ⟨ls, rfl, each⟩ := rest
        have list := derived _ List.mem_cons_self
        obtain ⟨strictly⟩ : Nonempty (PLift (Strictly (ls.map fun ℓ => .term (Φ.extend ℓ) b)
            (collect P.precision op ls) (.value v) rs')) := by
          cases each with
          | collect _ strictly => exact ⟨⟨strictly⟩⟩
          | map => simp at ops
          | find => simp at ops
          | quantifier => simp at ops
        cases strictly.down with
        | mk walk strict =>
          obtain ⟨values, outs, collected⟩ := strict_value strict
          have none : ∀ r ∈ rs', ¬ r.outcome.IsVeto := by
            rintro r hr ⟨m, em⟩
            have : r.outcome ∈ outcomes rs' := List.mem_map_of_mem hr
            rw [outs, em] at this
            obtain ⟨_, -, h⟩ := List.mem_map.mp this
            cases h
          have bodies := Sources.read_values (Sources.walk_all walk none) outs
            (fun r hr => derived r (List.mem_cons_of_mem _ hr))
          -- Every body has an index as its value.
          have indices : ∀ ℓ w, ℓ ∈ ls → Derives P σ (.term (Φ.extend ℓ) b) (.value w) →
              w = .index (entries w) := by
            intro ℓ w hℓ hw
            obtain ⟨ls', same, -, elements⟩ :=
              list_of (sound hP hσ list.evaluates _ _ _ _ ⟨frame, he, ne⟩ _ rfl)
            cases same
            have extended := frame_extend frame defined (wellFormed he).1 (elements ℓ hℓ)
            obtain ⟨es, rfl⟩ := index_of (item_of (sound hP hσ hw.evaluates _ _ _ _
              ⟨extended, hb, nb⟩ _ rfl))
            rfl
          have each' : List.Forall₂
              (fun ℓ es => Derives P σ (.term (Φ.extend ℓ) b) (.value (.index es)))
              ls (values.map entries) := by
            rw [List.forall₂_map_right_iff]
            have all : ∀ {ls' : List Thunk} {ws : List Value}, List.Forall₂
                (fun ℓ w => Derives P σ (.term (Φ.extend ℓ) b) (.value w)) ls' ws →
                (∀ ℓ ∈ ls', ℓ ∈ ls) → List.Forall₂ (fun ℓ w =>
                  Derives P σ (.term (Φ.extend ℓ) b) (.value (.index (entries w)))) ls' ws := by
              intro ls' ws h
              induction h with
              | nil => exact fun _ => .nil
              | @cons ℓ w _ _ h _ ih =>
                intro sub
                refine .cons ?_ (ih fun x hx => sub x (List.mem_cons_of_mem _ hx))
                rw [← indices ℓ w (sub ℓ List.mem_cons_self) h]
                exact h
            exact all bodies fun _ h => h
          have flat : (values.map entries).flatten = values.flatMap entries :=
            List.flatMap_def.symm
          refine ⟨ls, values.map entries, list, each', ?_, ?_, ⟨E, n, ds, parts, he, hb⟩, ?_⟩
          · rintro rfl
            have collected : uniqueOut values = .value v := Option.some.inj collected
            unfold uniqueOut at collected
            split at collected
            · unfold holds at collected
              cases collected
              refine ⟨_, rfl, ?_⟩
              simp only [flat, decide_eq_true_eq]
            · cases collected
          · rintro rfl
            have collected : indexOut values = .value v := Option.some.inj collected
            unfold indexOut at collected
            split at collected
            · split at collected
              · rename_i distinct
                cases collected
                rw [flat]
                exact ⟨rfl, distinct⟩
              · cases collected
            · cases collected
          · intro E' n' ds' parts' he' hb' x hx
            obtain ⟨es, hes, mem⟩ := List.mem_flatten.mp hx
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hes
            obtain ⟨k, hk, ew⟩ := List.mem_iff_getElem.mp hw
            have hk' : k < ls.length := bodies.length_eq ▸ hk
            have body : Derives P σ (.term (Φ.extend ls[k]) b) (.value w) :=
              ew ▸ bodies.get hk' hk
            have inside : ls[k] ∈ ls := List.getElem_mem hk'
            have read : (⟨.term (Φ.extend ls[k]) b, .value w⟩ : Read) ∈ rs' := by
              have site : Site.term (Φ.extend ls[k]) b ∈ rs'.map (·.site) := by
                rw [Sources.walk_all walk none]
                exact List.mem_map_of_mem inside
              obtain ⟨⟨s, o⟩, mem, same⟩ := List.mem_map.mp site
              dsimp only at same
              subst same
              have := derived _ (List.mem_cons_of_mem _ mem)
              cases this.unique body
              exact mem
            obtain ⟨ls', same, -, elements⟩ :=
              list_of (sound hP hσ list.evaluates _ _ _ _ ⟨frame, he', ne⟩ _ rfl)
            cases same
            have extended := frame_extend frame defined (wellFormed he').1 (elements _ inside)
            have typed : TermTyped P S σ (Φ.extend ls[k]) (Γ.bind E') b
                (.item (.index ds' parts' 1)) := ⟨frame_spec extended, hb', nb⟩
            rw [indices _ w inside body] at body
            have there := MeaningStability.reached_read reached whole (List.mem_cons_of_mem _ read)
            obtain ⟨Φ', a, as, vs, demanded, rest⟩ :=
              entries_made hP hσ _ _ _ _ _ _ _ there typed body x mem
            exact ⟨Φ', a, as, vs, .read whole (List.mem_cons_of_mem _ read) demanded, rest⟩

end Lemma.Meaning
