import Proofs.ValidSites

/-! Part 2b of `TreesValid`: literal arguments. One literal argument binds parameters of several
applications, which may have different types, and different levels. It has one type that fits all. -/

open Aeneas Aeneas.Std Result

namespace Lemma.Proofs.Valid

open Specification Arranging ir.program

variable {P : Meaning.Program} {S : Meaning.Signature} {R : Meaning.Ranking} {K W : Nat}

/-- The scope of the literal arguments of a definition, at a level. -/
def literalScope (f : Nat) (R : Meaning.Ranking) (L : Meaning.Level) : Meaning.Scope :=
  (Meaning.Scope.of f).ranked (some R) false fun _ => L

end Lemma.Proofs.Valid

namespace Lemma.Proofs.ValidLiterals

open Specification Arranging ir.program Valid

variable {P : Meaning.Program} {S : Meaning.Signature} {R : Meaning.Ranking} {K W : Nat}
  {site : TreeSite}

/-! ## Types of instances -/

/-- The type is of instances of these definitions, or of rows of one. -/
def IsInst (T : Meaning.Ty) (es : Finset Nat) : Prop :=
  T = .item (.inst es) ∨ ∃ d, T = .item (.row d) ∧ es = {d}

theorem inst_unique {T : Meaning.Ty} {es es' : Finset Nat} (h : IsInst T es) (h' : IsInst T es') :
    es = es' := by
  rcases h with rfl | ⟨d, rfl, rfl⟩ <;> rcases h' with h' | ⟨d', h', rfl⟩ <;> cases h' <;> rfl

theorem inst_of {T : Meaning.Ty} {ds : Finset Nat} (h : T.Fits (.item (.inst ds))) :
    ∃ es ⊆ ds, IsInst T es := by
  cases h with
  | item h =>
    cases h with
    | same => exact ⟨ds, Finset.Subset.refl _, .inl rfl⟩
    | inst hs => exact ⟨_, hs, .inl rfl⟩
    | @row d _ hd => exact ⟨{d}, Finset.singleton_subset_iff.mpr hd, .inr ⟨d, rfl, rfl⟩⟩

theorem inst_fits {T : Meaning.Ty} {es ds : Finset Nat} (h : IsInst T es) (hs : es ⊆ ds) :
    T.Fits (.item (.inst ds)) := by
  rcases h with rfl | ⟨d, rfl, rfl⟩
  · exact .item (.inst hs)
  · exact .item (.row (Finset.singleton_subset_iff.mp hs))

theorem lift_inst {T : Meaning.Ty} {es : Finset Nat} {D : Meaning.Definition}
    {e : Option Meaning.Path} (h : IsInst T es) : T.lift D e = .item (.inst es) := by
  rcases h with rfl | ⟨d, rfl, rfl⟩ <;> rfl

theorem inst_lift {T : Meaning.Ty} {es : Finset Nat} {D : Meaning.Definition}
    {e : Option Meaning.Path} (h : IsInst (T.lift D e) es) : IsInst T es := by
  cases T with
  | list E n => rcases h with h | ⟨d, h, rfl⟩ <;> cases h
  | item E =>
    cases E with
    | inst ds => exact h
    | row d =>
      rcases h with h | ⟨d', h, rfl⟩
      · cases h
        exact .inr ⟨d, rfl, rfl⟩
      · cases h
    | range x => cases x <;> rcases h with h | ⟨d, h, rfl⟩ <;> cases h
    | _ => rcases h with h | ⟨d, h, rfl⟩ <;> cases h

/-! ## Fields of instances -/

/-- The field of a definition is of instances of these definitions. -/
def FieldInst (P : Meaning.Program) (S : Meaning.Signature) (d label : Nat) (es : Finset Nat) : Prop :=
  ∃ T, Meaning.FieldType P S d label T ∧ IsInst T es

theorem field_unique {d label : Nat} {T T' : Meaning.Ty} (h : Meaning.FieldType P S d label T)
    (h' : Meaning.FieldType P S d label T') : T = T' := by
  cases h with
  | parameter h1 h2 =>
    cases h' with
    | parameter h3 h4 =>
      cases h1.symm.trans h3
      cases h2.symm.trans h4
      rfl
    | result h3 h4 =>
      cases h1.symm.trans h3
      cases h2.symm.trans h4
  | result h1 h2 =>
    cases h' with
    | parameter h3 h4 =>
      cases h1.symm.trans h3
      cases h2.symm.trans h4
    | result h3 h4 =>
      cases h1.symm.trans h3
      cases h2.symm.trans h4
      rfl

theorem field_inst_unique {d label : Nat} {es es' : Finset Nat} (h : FieldInst P S d label es)
    (h' : FieldInst P S d label es') : es = es' := by
  obtain ⟨T, h1, h2⟩ := h
  obtain ⟨T', h3, h4⟩ := h'
  cases field_unique h1 h3
  exact inst_unique h2 h4

theorem field_inst {d label : Nat} {e : Meaning.Term} {ds : Finset Nat}
    (h : Meaning.FieldFits P S d label e (.item (.inst ds))) : ∃ es ⊆ ds, FieldInst P S d label es := by
  obtain ⟨D, T, hD, hT, hf⟩ := h
  obtain ⟨es, hs, hi⟩ := inst_of hf
  exact ⟨es, hs, T, hT, inst_lift hi⟩

theorem field_fits {d label : Nat} {e : Meaning.Term} {es ds : Finset Nat}
    (h : FieldInst P S d label es) (hs : es ⊆ ds) :
    Meaning.FieldFits P S d label e (.item (.inst ds)) := by
  obtain ⟨T, hT, hi⟩ := h
  have hD : ∃ D, P.definitions[d]? = some D := by cases hT <;> exact ⟨_, by assumption⟩
  obtain ⟨D, hD⟩ := hD
  exact ⟨D, T, hD, hT, by rw [lift_inst hi]; exact .item (.inst hs)⟩

theorem field_nonempty {R : Option Meaning.Ranking} (hT : Meaning.TypedWith P S R) {d label : Nat}
    {es : Finset Nat} (h : FieldInst P S d label es) : es.Nonempty := by
  obtain ⟨T, ht, hi⟩ := h
  have hw : Meaning.WellFormed P (.of d) T := by
    cases ht with
    | parameter hD hf =>
      rcases Meaning.MeaningTypes.field_cases hf with ⟨x, p, e, hp⟩ | ⟨r, q, e, -⟩
      · cases e
        exact ((hT.definitions _ _ hD).parameters _ _ hp).wellFormed
      · cases e
    | result hD hf =>
      rcases Meaning.MeaningTypes.field_cases hf with ⟨x, p, e, -⟩ | ⟨r, q, e, hq⟩
      · cases e
      · cases e
        exact ((hT.definitions _ _ hD).results _ _ hq).1
  rcases hi with rfl | ⟨d', rfl, rfl⟩
  · exact hw.1
  · exact Finset.singleton_nonempty _

theorem field_weaken {d label : Nat} {e : Meaning.Term} {T T' : Meaning.Ty}
    (h : Meaning.FieldFits P S d label e T) (hf : T.Fits T') :
    Meaning.FieldFits P S d label e T' := by
  obtain ⟨D, U, hD, hU, h⟩ := h
  exact ⟨D, U, hD, hU, Meaning.MeaningTypes.fits_trans h hf⟩

/-! ## Paths -/

theorem deriv_weaken {Γ : Meaning.Scope} {t : Meaning.Term} {T T' : Meaning.Ty}
    (h : Deriv P S ⟨Γ, t, T⟩) (hf : T.Fits T') (hw : Meaning.WellFormed P Γ T') :
    Deriv P S ⟨Γ, t, T'⟩ := by
  cases h with
  | mk hr hτ hfits _ hp hb hl =>
    exact .mk (h := ⟨Γ, t, T'⟩) hr hτ (Meaning.MeaningTypes.fits_trans hfits hf) hw hp hb hl

/-- A path is of as few definitions as it can be. -/
def Least (P : Meaning.Program) (S : Meaning.Signature) (R : Meaning.Ranking) (f : Nat)
    (L : Meaning.Level) (ω : Meaning.Term) (es : Finset Nat) : Prop :=
  Deriv P S ⟨literalScope f R L, ω, .item (.inst es)⟩ ∧
    ∀ L' ds', Deriv P S ⟨literalScope f R L', ω, .item (.inst ds')⟩ → es ⊆ ds'

/-- A term that a rule gives one type at all levels. -/
theorem leaf_least {f : Nat} {L : Meaning.Level} {ω : Meaning.Term}
    (hu : ∀ {L L' ps b ls τ ps' b' ls' τ'}, Rule P S (literalScope f R L) ω ps b ls τ →
      Rule P S (literalScope f R L') ω ps' b' ls' τ' → τ = τ') {ds : Finset Nat}
    (h : Deriv P S ⟨literalScope f R L, ω, .item (.inst ds)⟩) :
    ∃ es ⊆ ds, Least P S R f L ω es := by
  cases h with
  | mk hr hτ hfits hw hp hb hl =>
    obtain ⟨es, hs, hi⟩ := inst_of hfits
    have hn : es.Nonempty := by
      rcases hi with rfl | ⟨d, rfl, rfl⟩
      · exact hτ.1
      · exact Finset.singleton_nonempty _
    refine ⟨es, hs, .mk (h := ⟨_, ω, _⟩) hr hτ (inst_fits hi (Finset.Subset.refl _))
      ⟨hn, fun d hd => hw.2 d (hs hd)⟩ hp hb hl, fun L' ds' h' => ?_⟩
    cases h' with
    | mk hr' _ hfits' =>
      cases hu hr hr'
      obtain ⟨es', hs', hi'⟩ := inst_of hfits'
      cases inst_unique hi hi'
      exact hs'

theorem project_inv {Γ : Meaning.Scope} {e : Meaning.Term} {label : Nat} {ds : Finset Nat}
    (h : Deriv P S ⟨Γ, .project e label, .item (.inst ds)⟩) : ∃ es,
      Deriv P S ⟨Γ, e, .item (.inst es)⟩ ∧
      (∀ d ∈ es, Meaning.FieldFits P S d label e (.item (.inst ds))) ∧
      ((∀ d ∈ es, Γ.FieldBelow P d label (Γ.Passes P e)) ∨
        ∃ d, es = {d} ∧ Deriv P S ⟨Γ, e, .item (.row d)⟩ ∧ Γ.FieldBelow P d label True) := by
  cases h with
  | mk hr hτ hfits hw hp hb hl =>
    cases hr with
    | project h1 h2 =>
      exact ⟨_, hp _ List.mem_cons_self, fun d hd => field_weaken (h1 d hd) hfits, .inl h2⟩
    | projectRow h1 h2 =>
      rename_i d
      have hd := hp _ List.mem_cons_self
      have hlt : d < P.definitions.length := by
        obtain ⟨D, -, hD, -⟩ := h1
        exact (List.getElem?_eq_some_iff.mp hD).1
      refine ⟨{d}, deriv_weaken hd (.item (.row (by simp))) ⟨by simp, by simpa using hlt⟩, ?_,
        .inr ⟨d, rfl, hd, h2⟩⟩
      intro d' hd'
      rw [Finset.mem_singleton.mp hd']
      exact field_weaken h1 hfits

theorem path_least_of (hT : Meaning.TypedWith P S (some R)) {f : Nat} {L : Meaning.Level} :
    ∀ (ω : Meaning.Term) {π : Meaning.Path} {ds : Finset Nat}, ω.path = some π →
      Deriv P S ⟨literalScope f R L, ω, .item (.inst ds)⟩ → ∃ es ⊆ ds, Least P S R f L ω es
  | .project e label, π, ds, hπ, h => by
    simp only [Meaning.Term.path, Option.map_eq_some_iff] at hπ
    obtain ⟨π', hπ', -⟩ := hπ
    obtain ⟨ds0, he, hfields, hbelow⟩ := project_inv h
    obtain ⟨es0, hs0, hl0, hmin⟩ := path_least_of hT e hπ' he
    have hne : es0.Nonempty := (deriv_formed hl0).1
    have hw : Meaning.DefinitionsIn P ds := deriv_formed h
    have hex : ∀ d ∈ es0, ∃ gs, gs ⊆ ds ∧ FieldInst P S d label gs := fun d hd =>
      field_inst (hfields d (hs0 hd))
    choose! G hG hGi using hex
    have hs : es0.biUnion G ⊆ ds := by
      intro x hx
      obtain ⟨d, hd, hx⟩ := Finset.mem_biUnion.mp hx
      exact hG d hd hx
    have hform : Meaning.WellFormed P (literalScope f R L) (.item (.inst (es0.biUnion G))) := by
      obtain ⟨d, hd⟩ := hne
      obtain ⟨x, hx⟩ := field_nonempty hT (hGi d hd)
      exact ⟨⟨x, Finset.mem_biUnion.mpr ⟨d, hd, hx⟩⟩, fun y hy => hw.2 y (hs hy)⟩
    have hfits : ∀ d ∈ es0, Meaning.FieldFits P S d label e (.item (.inst (es0.biUnion G))) :=
      fun d hd => field_fits (hGi d hd) (Finset.subset_biUnion_of_mem G hd)
    refine ⟨es0.biUnion G, hs, ?_, ?_⟩
    · rcases hbelow with hbelow | ⟨d, rfl, hrow, hbelow⟩
      · refine .mk (h := ⟨_, _, _⟩) (.project (ds := es0) hfits fun d hd => hbelow d (hs0 hd)) hform
          (.item .same) hform ?_ (by simp) (by simp)
        intro x hx
        rw [List.mem_singleton.mp hx]
        exact hl0
      · obtain ⟨d', hd'⟩ := hne
        cases Finset.mem_singleton.mp (hs0 hd')
        refine .mk (h := ⟨_, _, _⟩) (.projectRow (hfits _ hd') hbelow) hform
          (.item .same) hform ?_ (by simp) (by simp)
        intro x hx
        rw [List.mem_singleton.mp hx]
        exact hrow
    · intro L' ds' h'
      obtain ⟨ds1, he', hfields', -⟩ := project_inv h'
      have hsub := hmin L' ds1 he'
      intro x hx
      obtain ⟨d, hd, hx⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨gs, hgs, hgi⟩ := field_inst (hfields' d (hsub hd))
      cases field_inst_unique (hGi d hd) hgi
      exact hgs hx
  | .self, _, _, _, h => by
    refine leaf_least ?_ h
    intro _ _ _ _ _ _ _ _ _ _ h1 h2
    cases h1 with
    | self h1 =>
      cases h2 with
      | self h2 =>
        cases h1.symm.trans h2
        rfl
  | .parameter x, _, _, _, h => by
    refine leaf_least ?_ h
    intro _ _ _ _ _ _ _ _ _ _ h1 h2
    cases h1 with
    | parameter h1 =>
      cases h2 with
      | parameter h2 =>
        cases h1.symm.trans h2
        rfl
  | .result x, _, _, _, h => by
    refine leaf_least ?_ h
    intro _ _ _ _ _ _ _ _ _ _ h1 h2
    cases h1 with
    | result h1 =>
      cases h2 with
      | result h2 =>
        cases h1.symm.trans h2
        rfl
  | .binder k, _, _, _, h => by
    cases h with
    | mk hr =>
      cases hr with
      | binder h1 => simp [literalScope, Meaning.Scope.of, Meaning.Scope.ranked] at h1
  | .boolean _, _, _, h, _ | .number _, _, _, h, _ | .ratio _, _, _, h, _ | .text _, _, _, h, _
  | .date _ _, _, _, h, _ | .time _ _, _, _, h, _ | .instant, _, _, h, _
  | .primitive _ _, _, _, h, _ | .junction _ _, _, _, h, _ | .choose _ _, _, _, h, _
  | .veto _ _, _, _, h, _ | .isVeto _, _, _, h, _ | .apply _ _ _ _, _, _, h, _
  | .implicit _, _, _, h, _ | .list _, _, _, h, _ | .each _ _ _, _, _, h, _
  | .end _ _, _, _, h, _ | .quantity _ _ _ _, _, _, h, _ | .magnitude _ _ _, _, _, h, _
  | .keep _ _ _, _, _, h, _ | .fresh _ _ _ _, _, _, h, _ | .total _ _ _ _, _, _, h, _ => by
    simp [Meaning.Term.path] at h

/-! ## Measure literals -/

theorem unit_small {F u : Nat} (h : P.unit F u ≠ none) : u < ((P.families[F]?).getD []).length := by
  unfold Meaning.Program.unit at h
  cases hF : P.families[F]? with
  | none => simp [hF] at h
  | some units =>
    simp only [hF, Option.bind_eq_bind, Option.bind_some, ne_eq] at h
    simp only [Option.getD_some]
    by_contra hn
    exact h (by simpa using hn)

open Classical in
/-- All units that are literal, or that all these definitions declare. -/
noncomputable def unitsOf (P : Meaning.Program) (F : Nat) (es : Finset Nat) : Finset Nat :=
  (Finset.range ((P.families[F]?).getD []).length).filter fun v => P.unit F v ≠ none ∧
    (Meaning.IsLiteralUnit P F v ∨ ∀ d ∈ es, Meaning.IsDeclarer P F v d)

theorem mem_units {F v : Nat} {es : Finset Nat} : v ∈ unitsOf P F es ↔ P.unit F v ≠ none ∧
    (Meaning.IsLiteralUnit P F v ∨ ∀ d ∈ es, Meaning.IsDeclarer P F v d) := by
  classical
  exact ⟨fun h => (Finset.mem_filter.mp h).2,
    fun h => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (unit_small h.1), h⟩⟩

/-- A measure literal has an owner that spells the path. -/
def Spelled (T : Meaning.Term) (π : Meaning.Path) : Prop :=
  ∃ n F u ω, T = .quantity n F u (some ω) ∧ ω.path = some π

/-- A measure literal has a least type. -/
theorem quantity_least (hT : Meaning.TypedWith P S (some R)) {f : Nat} {L : Meaning.Level}
    {T : Meaning.Term} (hq : Meaning.IsQuantity T) {ty : Meaning.Ty}
    (h : Deriv P S ⟨literalScope f R L, T, ty⟩) : ∃ m,
      Deriv P S ⟨literalScope f R L, T, .item (.measure m)⟩ ∧
      (∀ π es, m.origin = .one π es → Spelled T π ∧ Least P S R f L π.term es) ∧
      ∀ L' ty', Deriv P S ⟨literalScope f R L', T, ty'⟩ →
        ∃ n, ty' = .item (.measure n) ∧ m.Fits n := by
  obtain ⟨n, F, u, ω, rfl⟩ := hq
  cases h with
  | mk hr hτ _ _ hp =>
    cases hr with
    | quantity hn hu ho hlit hbelow =>
      have fits : ∀ {m : Meaning.MeasureType} {ty' : Meaning.Ty},
          (Meaning.Ty.item (.measure m)).Fits ty' →
          ∃ n, ty' = .item (.measure n) ∧ m.Fits n := by
        intro m ty' hf
        cases hf with
        | item hf =>
          cases hf with
          | same => exact ⟨m, rfl, Meaning.MeaningTypes.measure_fits_refl m⟩
          | measure hf => exact ⟨_, rfl, hf⟩
      cases ho with
      | nobody =>
        have hsub : ∀ {Γ : Meaning.Scope} {V : Finset Nat},
            Meaning.MeasureIn P Γ ⟨F, V, .none⟩ → V ⊆ unitsOf P F ∅ := fun hm v hv =>
          mem_units.mpr ⟨hm.units v hv, .inr (by simp)⟩
        have hs := hsub hτ
        have hw : Meaning.WellFormed P (literalScope f R L)
            (.item (.measure ⟨F, unitsOf P F ∅, .none⟩)) :=
          ⟨⟨u, hs hu⟩, fun v hv => (mem_units.mp hv).1, u, hs hu, hlit rfl⟩
        refine ⟨⟨F, unitsOf P F ∅, .none⟩, .mk (h := ⟨_, _, _⟩) (.quantity hn (hs hu) .nobody hlit
          hbelow) hw (.item .same) hw (by simp) (by simp) (by simp), (fun _ _ e => by cases e), ?_⟩
        intro L' ty' h'
        cases h' with
        | mk hr' hτ' hf' =>
          cases hr' with
          | quantity _ _ ho' =>
            cases ho'
            obtain ⟨n', rfl, hm⟩ := fits hf'
            exact ⟨n', rfl, hm.family, hm.units.trans (hsub hτ'), hm.origin⟩
      | @path w π ds hπ =>
        have hsub : ∀ {Γ : Meaning.Scope} {V ds' es : Finset Nat}, es ⊆ ds' →
            Meaning.MeasureIn P Γ ⟨F, V, .one π ds'⟩ → V ⊆ unitsOf P F es := by
          intro Γ V ds' es hes hm v hv
          refine mem_units.mpr ⟨hm.units v hv, ?_⟩
          by_cases hl : Meaning.IsLiteralUnit P F v
          · exact .inl hl
          · refine .inr fun d hd => ?_
            rcases (hm.origin.2.2 d (hes hd)).2 v hv with h | h
            · exact absurd h hl
            · exact h
        obtain ⟨es, hes, hleast⟩ := path_least_of hT w hπ (hp _ List.mem_cons_self)
        have hs := hsub hes hτ
        have horigin := Meaning.MeasureIn.origin hτ
        have hne : es.Nonempty := (deriv_formed hleast.1).1
        have hw : Meaning.WellFormed P (literalScope f R L)
            (.item (.measure ⟨F, unitsOf P F es, .one π es⟩)) :=
          ⟨⟨u, hs hu⟩, fun v hv => (mem_units.mp hv).1, horigin.1, hne, fun d hd =>
            ⟨(horigin.2.2 d (hes hd)).1, fun v hv => (mem_units.mp hv).2.imp_right fun h => h d hd⟩⟩
        refine ⟨⟨F, unitsOf P F es, .one π es⟩, .mk (h := ⟨_, _, _⟩) (.quantity hn (hs hu) (.path hπ)
          hlit hbelow) hw (.item .same) hw ?_ (by simp) (by simp), ?_, ?_⟩
        · intro x hx
          rw [List.mem_singleton.mp hx]
          exact hleast.1
        · intro π' es' e
          cases e
          exact ⟨⟨n, F, u, w, rfl, hπ⟩, Meaning.MeaningTypes.path_spells hπ ▸ hleast⟩
        · intro L' ty' h'
          cases h' with
          | mk hr' hτ' hf' _ hp' =>
            cases hr' with
            | quantity _ _ ho' =>
              cases ho' with
              | path hπ' =>
                cases hπ.symm.trans hπ'
                obtain ⟨n', rfl, hm⟩ := fits hf'
                have hes' := hleast.2 _ _ (hp' _ List.mem_cons_self)
                exact ⟨n', rfl, hm.family, hm.units.trans (hsub hes' hτ'),
                  Meaning.MeaningTypes.origin_fits_trans (.one hes') hm.origin⟩

/-! ## Ranges of measure literals -/

theorem range_rule {Γ : Meaning.Scope} {a b : Meaning.Term} {parts : List Hyp} {body : Option Hyp}
    {literals : List LiteralUse} {τ : Meaning.Ty}
    (h : Rule P S Γ (.primitive .range [a, b]) parts body literals τ) : ∃ x : Meaning.EndType,
      parts = [⟨Γ, a, .item x.base⟩, ⟨Γ, b, .item x.base⟩] ∧ body = none ∧ literals = [] ∧
        τ = .item (.range x) := by
  cases h with
  | plain _ _ ht => cases ht <;> simp_all
  | scaling hs => simp [Meaning.Scaling] at hs
  | comparison hs => simp [Meaning.Comparison] at hs
  | range => exact ⟨_, rfl, rfl, rfl, rfl⟩

/-- The units of both, and the origin of both, or several. -/
noncomputable def joined (a b : Meaning.MeasureType) : Meaning.MeasureType :=
  open Classical in ⟨a.family, a.units ∩ b.units, if a.origin = b.origin then a.origin else .several⟩

theorem joined_left (a b : Meaning.MeasureType) : a.Fits (joined a b) := by
  refine ⟨rfl, Finset.inter_subset_left, ?_⟩
  unfold joined
  simp only
  split
  · exact Meaning.MeaningTypes.origin_fits_refl _
  · exact .several

theorem joined_right {a b : Meaning.MeasureType} (h : a.family = b.family) : b.Fits (joined a b) := by
  refine ⟨h.symm, Finset.inter_subset_right, ?_⟩
  unfold joined
  simp only
  split
  · rename_i e
    rw [e]
    exact Meaning.MeaningTypes.origin_fits_refl _
  · exact .several

theorem joined_fits {a b c : Meaning.MeasureType} (ha : a.Fits c) (hb : b.Fits c)
    (h : ∀ π es es', a.origin = .one π es → b.origin = .one π es' → es = es') :
    (joined a b).Fits c := by
  refine ⟨ha.family, Finset.subset_inter ha.units hb.units, ?_⟩
  unfold joined
  simp only
  split
  · exact ha.origin
  · rename_i hne
    obtain ⟨G, V, oc⟩ := c
    have h1 : a.origin.Fits oc := ha.origin
    have h2 : b.origin.Fits oc := hb.origin
    change a.origin ≠ b.origin at hne
    change Meaning.Origin.Fits .several oc
    generalize a.origin = oa at h h1 hne
    generalize b.origin = ob at h h2 hne
    cases h1 with
    | several => exact .several
    | none =>
      cases h2
      exact absurd rfl hne
    | one _ =>
      cases h2 with
      | one _ => exact absurd (by rw [h _ _ _ rfl rfl]) hne

theorem joined_formed {Γ : Meaning.Scope} {a b c : Meaning.MeasureType} (hf : (joined a b).Fits c)
    (hc : Meaning.MeasureIn P Γ c) (ha : Meaning.MeasureIn P Γ a) :
    Meaning.MeasureIn P Γ (joined a b) := by
  have hunits : (joined a b).units ⊆ a.units := Finset.inter_subset_left
  refine ⟨hc.some.mono hf.units, fun v hv => ha.units v (hunits hv), ?_⟩
  have known : (∃ v ∈ c.units, Meaning.IsLiteralUnit P c.family v) →
      ∃ v ∈ (joined a b).units, Meaning.IsLiteralUnit P (joined a b).family v := by
    rintro ⟨v, hv, hl⟩
    exact ⟨v, hf.units hv, by rw [hf.family]; exact hl⟩
  obtain ⟨G, V, oc⟩ := c
  have h1 : (joined a b).origin.Fits oc := hf.origin
  have h2 : Meaning.OriginIn P Γ G V oc := hc.origin
  generalize ho : (joined a b).origin = o at h1 ⊢
  cases o with
  | none => cases h1 <;> exact known h2
  | several =>
    cases h1
    exact known h2
  | one π es =>
    have h3 := ha.origin
    unfold joined at ho
    simp only at ho
    split at ho
    · rw [ho] at h3
      exact ⟨h3.1, h3.2.1, fun d hd => ⟨(h3.2.2 d hd).1, fun v hv => (h3.2.2 d hd).2 v (hunits hv)⟩⟩
    · cases ho

/-- The path is of an owner in the literal argument. -/
def SpelledIn (T : Meaning.Term) (π : Meaning.Path) : Prop :=
  Spelled T π ∨ ∃ a b, T = .primitive .range [a, b] ∧ (Spelled a π ∨ Spelled b π)

/-- A literal argument has a least type. -/
theorem literal_least (hT : Meaning.TypedWith P S (some R)) {f : Nat} {L : Meaning.Level}
    {T : Meaning.Term} (hq : Meaning.IsLiteralArgument T) {ty : Meaning.Ty}
    (h : Deriv P S ⟨literalScope f R L, T, ty⟩) : ∃ m E, (E = .measure m ∨ E = .range (.measure m)) ∧
      Deriv P S ⟨literalScope f R L, T, .item E⟩ ∧
      (∀ π es, m.origin = .one π es → SpelledIn T π) ∧
      ∀ L' ty', Deriv P S ⟨literalScope f R L', T, ty'⟩ → (Meaning.Ty.item E).Fits ty' := by
  rcases hq with hq | ⟨a, b, rfl, ha, hb⟩
  · obtain ⟨m, h1, h2, h3⟩ := quantity_least hT hq h
    refine ⟨m, _, .inl rfl, h1, fun π es e => .inl (h2 π es e).1, fun L' ty' h' => ?_⟩
    obtain ⟨n, rfl, hn⟩ := h3 L' ty' h'
    exact .item (.measure hn)
  · cases h with
    | mk hr hτ hf hw hp =>
      obtain ⟨x, rfl, -, -, rfl⟩ := range_rule hr
      have hpa : Deriv P S ⟨literalScope f R L, a, .item x.base⟩ := hp _ (by simp)
      have hpb : Deriv P S ⟨literalScope f R L, b, .item x.base⟩ := hp _ (by simp)
      obtain ⟨ma, ha1, ha2, ha3⟩ := quantity_least hT ha hpa
      obtain ⟨mb, hb1, hb2, hb3⟩ := quantity_least hT hb hpb
      have both : ∀ π es es', ma.origin = .one π es → mb.origin = .one π es' → es = es' := by
        intro π es es' e e'
        have h1 := (ha2 π es e).2
        have h2 := (hb2 π es' e').2
        exact Finset.Subset.antisymm (h1.2 _ _ h2.1) (h2.2 _ _ h1.1)
      have ends : ∀ {L' : Meaning.Level} {x : Meaning.EndType},
          Deriv P S ⟨literalScope f R L', a, .item x.base⟩ →
          Deriv P S ⟨literalScope f R L', b, .item x.base⟩ →
          ∃ n, x = .measure n ∧ ma.Fits n ∧ mb.Fits n := by
        intro L' x h1 h2
        obtain ⟨n, e1, hn1⟩ := ha3 _ _ h1
        obtain ⟨n', e2, hn2⟩ := hb3 _ _ h2
        cases x with
        | scalar => cases e1
        | measure m =>
          cases e1
          cases e2
          exact ⟨_, rfl, hn1, hn2⟩
      obtain ⟨n, rfl, hna, hnb⟩ := ends hpa hpb
      have hjoin := joined_fits hna hnb both
      have hjw : Meaning.MeasureIn P (literalScope f R L) (joined ma mb) :=
        joined_formed hjoin hτ (deriv_formed ha1)
      refine ⟨joined ma mb, .range (.measure (joined ma mb)), .inr rfl, ?_, ?_, ?_⟩
      · refine .mk (h := ⟨_, _, _⟩) (.range (R := .measure (joined ma mb))) hjw (.item .same) hjw ?_
          (by simp) (by simp)
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact deriv_weaken ha1 (.item (.measure (joined_left _ _))) hjw
        · rw [List.mem_singleton.mp hy]
          exact deriv_weaken hb1 (.item (.measure (joined_right (hna.family.trans hnb.family.symm)))) hjw
      · intro π es e
        refine .inr ⟨a, b, rfl, .inl ?_⟩
        unfold joined at e
        simp only at e
        split at e
        · exact (ha2 π es e).1
        · cases e
      · intro L' ty' h'
        cases h' with
        | mk hr' _ hf' _ hp' =>
          obtain ⟨x, rfl, -, -, rfl⟩ := range_rule hr'
          have hpa' : Deriv P S ⟨literalScope f R L', a, .item x.base⟩ := hp' _ (by simp)
          have hpb' : Deriv P S ⟨literalScope f R L', b, .item x.base⟩ := hp' _ (by simp)
          obtain ⟨n', rfl, hna', hnb'⟩ := ends hpa' hpb'
          exact Meaning.MeaningTypes.fits_trans (.item (.range (joined_fits hna' hnb' both))) hf'

/-! ## Labels -/

theorem spelled_fine {ts : List ir.tree.Term} {T : Meaning.Term} (ht : TreeTerms site ts [T])
    {π : Meaning.Path} (h : Spelled T π) (hl : ts.length ≤ Usize.max) : LabelsFine π.labels := by
  obtain ⟨n, F, u, ω, rfl, hπ⟩ := h
  obtain ⟨us, x, parts, rfl, h1, hc⟩ := ValidSites.tree_one ht
  generalize x.form = g at hc
  cases hc with
  | owned =>
    obtain ⟨h2, h3⟩ := path_fine h1 π hπ
    rw [List.length_append] at hl
    exact ⟨by omega, h3⟩

theorem spelled_in_fine {ts : List ir.tree.Term} {T : Meaning.Term} (ht : TreeTerms site ts [T])
    {π : Meaning.Path} (h : SpelledIn T π) (hl : ts.length ≤ Usize.max) : LabelsFine π.labels := by
  rcases h with h | ⟨a, b, rfl, h⟩
  · exact spelled_fine ht h hl
  · obtain ⟨us, x, parts, rfl, h1, hc⟩ := ValidSites.tree_one ht
    generalize x.form = g at hc
    cases hc with
    | primitive =>
      obtain ⟨t1, t2, rfl, h2, h3⟩ := ValidSites.trees_split (A := [a]) (B := [b]) h1
      simp only [List.length_append] at hl
      rcases h with h | h
      · exact spelled_fine h2 h (by omega)
      · exact spelled_fine h3 h (by omega)

theorem least_rank {α : Type} {p : α → Prop} (rank : α → Nat) (h : ∃ a, p a) :
    ∃ a, p a ∧ ∀ b, p b → rank a ≤ rank b := by
  classical
  have hex : ∃ n, ∃ a, p a ∧ rank a = n := by
    obtain ⟨a, ha⟩ := h
    exact ⟨_, a, ha, rfl⟩
  obtain ⟨a, ha, hr⟩ := Nat.find_spec hex
  exact ⟨a, ha, fun b hb => by rw [hr]; exact Nat.find_min' hex ⟨b, hb, rfl⟩⟩

theorem annotated (hS : Meaning.TypedWith P S (some R)) (hf : Fine P S K W)
    (site : TreeSite) {f : Nat} {D : Meaning.Definition}
    (hD : P.definitions[f]? = some D) (hc : D.parameters.length = site.count)
    {ts : List ir.tree.Term} {T : Meaning.Term} (ht : TreeTerms site ts [T]) (hW : ts.length ≤ W)
    (hT : Meaning.IsLiteralArgument T) (uses : LiteralUse → Prop)
    (hn : ∃ u, uses u)
    (hu : ∀ u, uses u → u.hyp.scope = literalScope f R u.level ∧ u.hyp.term = T ∧ Deriv P S u.hyp) :
    ∃ us infos L, SameList ts us ∧ SpotTyped P S site us ⟨literalScope f R L, [], infos⟩ ∧
      ∃ x info, us.getLast? = some x ∧ infos.getLast? = some info ∧ info.term = T ∧
        ∀ u, uses u → info.level.rank ≤ u.level.rank ∧
          (writtenType site.count x.ty).Fits u.hyp.ty := by
  have hd : ∀ u, uses u → Deriv P S ⟨literalScope f R u.level, T, u.hyp.ty⟩ := by
    intro u h
    obtain ⟨h1, h2, h3⟩ := hu u h
    rw [← h1, ← h2]
    exact h3
  obtain ⟨u0, h0, hmin⟩ := least_rank (fun u : LiteralUse => u.level.rank) hn
  obtain ⟨m, E, hE, hderiv, hspelled, hleast⟩ := literal_least hS hT (hd u0 h0)
  have hlen : ts.length ≤ Usize.max := hW.trans hf.weight
  have hlt := (List.getElem?_eq_some_iff.mp hD).1
  have hmeasured : E.measured = some m := by rcases hE with rfl | rfl <;> rfl
  have hfine : TyFine (.item E) := by
    refine ⟨⟨?_, ?_⟩, fun _ _ e => by cases e⟩
    · intro m' π ds e ho
      cases hmeasured.symm.trans e
      exact spelled_in_fine ht (hspelled π ds ho) hlen
    · intro ds parts n e
      rcases hE with rfl | rfl <;> cases e
  obtain ⟨us, infos, h1, h2, ⟨x, info, hx, hi, hasked⟩, -⟩ := annotated_site (heights := [])
    (start := 0) hf site (h := ⟨literalScope f R u0.level, T, .item E⟩) ht hderiv hW
    ⟨fun d e => by cases e; exact hlt, by simp [literalScope, Meaning.Scope.of, Meaning.Scope.ranked],
      fun _ hT => by simp [literalScope, Meaning.Scope.of, Meaning.Scope.ranked] at hT⟩
    (fun d D' e hD' => by cases e; cases hD.symm.trans hD'; exact hc)
    ⟨⟨R, [], false, u0.level⟩, rfl, rfl, by simp⟩
  refine ⟨us, infos, u0.level, h1, h2, x, info, hx, hi, hasked.term.symm, fun u h => ?_⟩
  have hlevel : info.level = u0.level :=
    ValidSites.at_level (Γ := literalScope f R u0.level) (r := ⟨R, [], false, u0.level⟩) rfl
      hasked.scope
  refine ⟨by rw [hlevel]; exact hmin u h, ?_⟩
  have hfits := hasked.fits
  rw [cap_same hfine (fun _ _ e => by cases e)] at hfits
  exact Meaning.MeaningTypes.fits_trans hfits (hleast _ _ (hd u h))

end Lemma.Proofs.ValidLiterals

namespace Lemma.Proofs.Valid

open Specification Arranging ir.program

variable {P : Meaning.Program} {S : Meaning.Signature} {R : Meaning.Ranking} {K W : Nat}

/-- A path that is of some definitions, for some sets of them, is of those that are in all. By
induction over the path: the instance of the scope is of one definition; a field has one declared type;
and a projection is of the fields in the definitions that its operand is of, which are fewer. What it
reads is below, since it reads no more than what it reads at that level with one of the sets. A declared type is
well formed (`TypedWith`), so a field is of some definition. -/
theorem path_least (hT : Meaning.TypedWith P S (some R)) {f : Nat} {L : Meaning.Level}
    {ω : Meaning.Term}
    {π : Meaning.Path} (hπ : ω.path = some π) {ds : Finset Nat}
    (h : Deriv P S ⟨literalScope f R L, ω, .item (.inst ds)⟩) : ∃ es ⊆ ds,
      Deriv P S ⟨literalScope f R L, ω, .item (.inst es)⟩ ∧
      ∀ L' ds', Deriv P S ⟨literalScope f R L', ω, .item (.inst ds')⟩ → es ⊆ ds' := by
  obtain ⟨es, hs, hl⟩ := ValidLiterals.path_least_of hT ω hπ h
  exact ⟨es, hs, hl.1, hl.2⟩

/-- A literal argument is typed for all its uses. At the level of the least rank of them. A measure
literal has all units that are literal or that every definition of its owner declares, the fewest
definitions of its owner (`path_least`), and so a type that fits the type by every use: that has fewer
units, and more definitions or several origins. A range has the units of both ends, and the origin of
both, or several when they differ. Its types can be written: there are no lists, and the paths are
spelled. The layers are as in `annotated_site`. -/
theorem annotated_literal (hS : Meaning.TypedWith P S (some R)) (hf : Fine P S K W)
    (site : TreeSite) {f : Nat} {D : Meaning.Definition}
    (hD : P.definitions[f]? = some D) (hc : D.parameters.length = site.count)
    {ts : List ir.tree.Term} {T : Meaning.Term} (ht : TreeTerms site ts [T]) (hW : ts.length ≤ W)
    (hT : Meaning.IsLiteralArgument T) (uses : LiteralUse → Prop)
    (hn : ∃ u, uses u)
    (hu : ∀ u, uses u → u.hyp.scope = literalScope f R u.level ∧ u.hyp.term = T ∧ Deriv P S u.hyp) :
    ∃ us infos L, SameList ts us ∧ SpotTyped P S site us ⟨literalScope f R L, [], infos⟩ ∧
      ∃ x info, us.getLast? = some x ∧ infos.getLast? = some info ∧ info.term = T ∧
        ∀ u, uses u → info.level.rank ≤ u.level.rank ∧
          (writtenType site.count x.ty).Fits u.hyp.ty :=
  ValidLiterals.annotated hS hf site hD hc ht hW hT uses hn hu

/-! ## What is in a literal argument

`Meaning.IsLiteralArgument` says nothing of owners. That they are paths comes from typing. -/

/-- A measure literal with a path as owner, or without an owner. -/
def PathQuantity (T : Meaning.Term) : Prop := ∃ n F u ω, T = .quantity n F u ω ∧
  ∀ e, ω = some e → ∃ π, e.path = some π

/-- A literal argument whose owners are paths. -/
def PathLiteral (T : Meaning.Term) : Prop := PathQuantity T ∨
  ∃ a b, T = .primitive .range [a, b] ∧ PathQuantity a ∧ PathQuantity b

/-- The owner of a measure literal that is typed is a path. -/
theorem rule_quantity {Γ : Meaning.Scope} {T : Meaning.Term} {parts : List Hyp} {body : Option Hyp}
    {literals : List LiteralUse} {τ : Meaning.Ty} (h : Rule P S Γ T parts body literals τ)
    (hT : Meaning.IsQuantity T) : PathQuantity T := by
  obtain ⟨n, F, u, ω, rfl⟩ := hT
  refine ⟨n, F, u, ω, rfl, ?_⟩
  cases h with
  | quantity _ _ ho =>
    intro e he
    cases ho with
    | nobody => cases he
    | path hp =>
      obtain rfl := Option.some.inj he
      exact ⟨_, hp⟩

theorem items_terms (Γ : Meaning.Scope) : ∀ (es : List Meaning.Term) (Es : List Meaning.Base),
    es.length = Es.length → (items Γ es Es).map (·.term) = es
  | [], [], _ => rfl
  | e :: es, E :: Es, h => by
    have := items_terms Γ es Es (by simpa using h)
    simpa [items] using this

/-- What a rule asks of a primitive is of its operands. -/
theorem rule_primitive {Γ : Meaning.Scope} {op : Meaning.Operator} {es : List Meaning.Term}
    {parts : List Hyp} {body : Option Hyp} {literals : List LiteralUse} {τ : Meaning.Ty}
    (h : Rule P S Γ (.primitive op es) parts body literals τ) : parts.map (·.term) = es := by
  cases h with
  | plain _ h => exact items_terms _ _ _ h
  | scaling _ h => exact items_terms _ _ _ h
  | entry h => simp [items_terms _ _ _ h]
  | lookup h => simp [items_terms _ _ _ h]
  | _ => rfl

/-- The owners of a literal argument with a derivation are paths. -/
theorem deriv_literal {h : Hyp} (hd : Deriv P S h) (hT : Meaning.IsLiteralArgument h.term) :
    PathLiteral h.term := by
  have one : ∀ x : Hyp, Deriv P S x → Meaning.IsQuantity x.term → PathQuantity x.term := by
    intro x hx hq
    cases hx with
    | mk hr => exact rule_quantity hr hq
  rcases hT with hT | ⟨a, b, hT, ha, hb⟩
  · exact .inl (one h hd hT)
  · cases hd with
    | mk hr _ _ _ hp =>
      rw [hT] at hr
      have hm := rule_primitive hr
      refine .inr ⟨a, b, hT, ?_, ?_⟩
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (hm ▸ List.mem_cons_self : a ∈ _)
        exact one x (hp x hx) ha
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp
          (hm ▸ List.mem_cons_of_mem _ List.mem_cons_self : b ∈ _)
        exact one x (hp x hx) hb

/-- The owners of a literal argument in a typed spot are paths. -/
theorem typed_literal {site : TreeSite} {ts : List ir.tree.Term} {I : SpotInfo}
    (h : SpotTyped P S site ts I) {info : Info} (hl : I.infos.getLast? = some info)
    (hT : Meaning.IsLiteralArgument info.term) : PathLiteral info.term := by
  have at_ : ∀ (i : Nat) y, I.infos[i]? = some y → ∃ x,
      NodeTyped P S site I.scope I.heights x y (partInfos ts I.infos i) := by
    intro i y hy
    have hi := (List.getElem?_eq_some_iff.mp hy).1
    rw [h.length] at hi
    exact ⟨_, h.node i _ y (List.getElem?_eq_getElem hi) hy⟩
  rw [List.getLast?_eq_getElem?] at hl
  obtain ⟨x, hx⟩ := at_ _ _ hl
  rcases hT with hT | ⟨a, b, hT, ha, hb⟩
  · exact .inl (rule_quantity hx.rule hT)
  · have hr := hx.rule
    rw [hT] at hr
    have hm := rule_primitive hr
    have one : ∀ e ∈ info.parts.map (·.term), Meaning.IsQuantity e → PathQuantity e := by
      intro e he hq
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp he
      have part : ∀ {l : List (Info × ir.program.Ty)} {m : List Hyp},
          List.Forall₂ (AsAsked site.count I.scope) l m → z ∈ m →
          ∃ c ∈ l, z.term = c.1.term := by
        intro l m hf
        induction hf with
        | nil => exact fun hz => by simp at hz
        | cons hc _ ih =>
          intro hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact ⟨_, by simp, hc.term⟩
          · obtain ⟨c, hc, e⟩ := ih hz
            exact ⟨c, by simp [hc], e⟩
      obtain ⟨c, hc, e⟩ := part hx.asked hz
      obtain ⟨j, -, hj⟩ := List.mem_filterMap.mp hc
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hj
      obtain ⟨w, -, y, hy, hj⟩ := hj
      obtain rfl := Option.some.inj hj
      obtain ⟨x', hx'⟩ := at_ j y hy
      rw [e] at hq ⊢
      exact rule_quantity hx'.rule hq
    exact .inr ⟨a, b, hT, one a (by rw [hm]; simp) ha, one b (by rw [hm]; simp) hb⟩

/-- No application and no list operator is in the term. -/
def Simple (T : Meaning.Term) : Prop := ∀ s, Meaning.Occurs T s →
  (∀ f n arguments providers, s ≠ .apply f n arguments providers) ∧
  (∀ op e b, s ≠ .each op e b) ∧ ∀ F ω e b, s ≠ .total F ω e b

theorem simple_of {T : Meaning.Term}
    (h1 : ∀ f n arguments providers, T ≠ .apply f n arguments providers)
    (h2 : ∀ op e b, T ≠ .each op e b) (h3 : ∀ F ω e b, T ≠ .total F ω e b)
    (hp : ∀ s ∈ T.parts, Simple s) : Simple T := by
  intro s hs
  cases hs with
  | self => exact ⟨h1, h2, h3⟩
  | part hu ho => exact hp _ hu _ ho

theorem path_simple : ∀ (T : Meaning.Term) (π : Meaning.Path), T.path = some π → Simple T
  | .project T label, π, hπ => by
    simp only [Meaning.Term.path, Option.map_eq_some_iff] at hπ
    obtain ⟨π', hπ', -⟩ := hπ
    refine simple_of (by simp) (by simp) (by simp) ?_
    intro s hs
    rw [List.mem_singleton.mp hs]
    exact path_simple T π' hπ'
  | .self, _, _ | .parameter _, _, _ | .result _, _, _ | .binder _, _, _ =>
    simple_of (by simp) (by simp) (by simp) (by simp [Meaning.Term.parts])
  | .boolean _, _, h | .number _, _, h | .ratio _, _, h | .text _, _, h | .date _ _, _, h
  | .time _ _, _, h | .instant, _, h | .primitive _ _, _, h | .junction _ _, _, h
  | .choose _ _, _, h | .veto _ _, _, h | .isVeto _, _, h | .apply _ _ _ _, _, h
  | .implicit _, _, h | .list _, _, h | .each _ _ _, _, h | .end _ _, _, h
  | .quantity _ _ _ _, _, h | .magnitude _ _ _, _, h | .keep _ _ _, _, h
  | .fresh _ _ _ _, _, h | .total _ _ _ _, _, h => by
    simp [Meaning.Term.path] at h

theorem quantity_simple {T : Meaning.Term} (h : PathQuantity T) : Simple T := by
  obtain ⟨n, F, u, ω, rfl, hω⟩ := h
  refine simple_of (by simp) (by simp) (by simp) ?_
  intro s hs
  simp only [Meaning.Term.parts, Option.mem_toList] at hs
  obtain ⟨π, hπ⟩ := hω s hs
  exact path_simple s π hπ

theorem literal_simple {T : Meaning.Term} (h : PathLiteral T) : Simple T := by
  rcases h with h | ⟨a, b, rfl, ha, hb⟩
  · exact quantity_simple h
  · refine simple_of (by simp) (by simp) (by simp) ?_
    intro s hs
    simp only [Meaning.Term.parts, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact quantity_simple ha
    · exact quantity_simple hb

/-- Trees of terms without applications and list operators have none. -/
theorem trees_simple {site : TreeSite} {ts : List ir.tree.Term} {Ts : List Meaning.Term}
    (h : TreeTerms site ts Ts) : (∀ T ∈ Ts, Simple T) →
    ∀ x ∈ ts, (∀ a, x.form ≠ .Apply a) ∧ bodyOf x.form = none := by
  induction h using TreeTerms.rec (motive_1 := fun _ _ _ _ _ => True) with
  | nil => exact fun _ x hx => by simp at hx
  | @term site ts u others parts T _ hc ih _ =>
    intro hs x hx
    have hT := hs T (by simp)
    rcases List.mem_append.mp hx with hx | hx
    · refine ih (fun U hU => ?_) x hx
      rcases List.mem_append.mp hU with hU | hU
      · exact hs U (by simp [hU])
      · exact fun s ho => hT s (.part (TreesAccepted.composes_parts hc U hU) ho)
    · rw [List.mem_singleton.mp hx]
      obtain ⟨h1, h2, h3⟩ := hT T .self
      generalize u.form = form at hc
      cases hc with
      | apply => exact absurd rfl (h1 _ _ _ _)
      | each => exact absurd rfl (h2 _ _ _)
      | total => exact absurd rfl (h3 _ _ _ _)
      | totalOwned => exact absurd rfl (h3 _ _ _ _)
      | _ => exact ⟨fun _ h => (nomatch h), rfl⟩
  | _ => trivial

/-- A literal argument whose owners are paths has no applications and no list operators: its terms are
measure literals, a range and the paths of owners. The owners are paths by `deriv_literal` for a use of
the literal, or by `typed_literal` for its spot. -/
theorem literal_plain {site : TreeSite} {ts : List ir.tree.Term} {T : Meaning.Term}
    (ht : TreeTerms site ts [T]) (hT : PathLiteral T) :
    ∀ x ∈ ts, (∀ a, x.form ≠ .Apply a) ∧ bodyOf x.form = none :=
  trees_simple ht fun U hU => by
    rw [List.mem_singleton.mp hU]
    exact literal_simple hT

end Lemma.Proofs.Valid
