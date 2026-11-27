import Proofs.MeaningTypes
import Proofs.MeaningScales

/-! The limits of values (`CORE.md` 3.1, 3.4 and 8.2): every value of a site that an evaluation
reaches is within them. None of this rests on soundness. -/

namespace Lemma.Meaning

namespace MeaningTypes

variable {P : Program} {S : Signature} {σ : Request}

/-! ## Values of strict operators -/

theorem strict_value {f : List Value → Option Outcome} {os : List Outcome} {v : Value}
    (h : Strict f os (.value v)) :
    ∃ vs : List Value, os = vs.map .value ∧ f vs = some (.value v) := by
  cases h with | value h => exact ⟨_, rfl, h⟩

/-- What depends on scales has a value only of what some scales give. -/
theorem scaled_value {F : Nat} {W : List (Nat × Thunk)} {us : List Nat}
    {f : (Nat → Except Cause ℚ) → Option Outcome} {v : Value}
    (h : Scaled P σ F W us f (.value v)) : ∃ scale, f scale = some (.value v) := by
  cases h with
  | unowned _ _ hs =>
    obtain ⟨_, -, e⟩ := strict_value hs
    cases e
  | scales _ _ _ _ hs =>
    obtain ⟨_, -, e⟩ := strict_value hs
    exact ⟨_, e⟩

theorem sized_value {F : Nat} {W : List (Nat × Thunk)} {us : List Nat}
    {f : (Nat → Except Cause ℚ) → Option Outcome} {v : Value} {rs : List Read}
    (h : Sized P F W us f (.value v) rs) : ∃ scale, f scale = some (.value v) := by
  cases h with
  | unowned _ _ hs =>
    obtain ⟨_, -, e⟩ := strict_value hs
    cases e
  | scales _ _ _ h =>
    cases h with
    | mk _ hs =>
      obtain ⟨_, -, e⟩ := strict_value hs
      exact ⟨_, e⟩

theorem junction_boolean {β : Bool} {os : List Outcome} {v : Value}
    (h : Junction β os (.value v)) : ∃ b, v = .boolean b := by
  cases h with
  | absorbed => exact ⟨_, rfl⟩
  | all => exact ⟨_, rfl⟩

theorem refines_value {i : Instance} {f : Nat → Outcome} {cs : List Predicate} {o : Outcome}
    {v : Value} (h : Refines P σ i f cs o (.value v)) : o = .value v := by
  cases h with
  | without _ => rfl
  | value _ hs =>
    obtain ⟨vs, -, e⟩ := strict_value hs
    exact Option.some.inj e

/-! ## The sites that are read -/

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

theorem derived_tail {r : Read} {rs : List Read}
    (h : AllDerived P σ (r :: rs)) : AllDerived P σ rs :=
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

/-! ## The parts of typed terms -/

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
  | measuredPlain h _ => exact types_mem h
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

/-- The terms that a descriptor names are typed, when each of them is an owner. -/
theorem named_typed {Γ : Scope} {η : List (Nat × Taken Term)} {O : Nat → Origin}
    (h : ∀ G ω, (G, Taken.named ω) ∈ η → OriginOf P S Γ (some ω) (O G)) :
    ∀ e ∈ η.filterMap (·.2.term), ∃ T, HasType P S Γ e T := by
  intro e he
  obtain ⟨⟨G, t⟩, hm, ht⟩ := List.mem_filterMap.mp he
  cases t with
  | operand => cases ht
  | several => cases ht
  | named ω =>
    cases ht
    obtain ⟨_, _, -, -, htyped⟩ := origin_some (h G _ hm)
    exact ⟨_, htyped⟩

/-- The owners that a measure literal names are typed. -/
theorem owners_typed {Γ : Scope} {n : ℚ} {F u : Nat} {ω : List (Nat × Term)} {T : Ty}
    (hr : RuleType P S Γ (.quantity n F u ω) T) :
    ∀ e ∈ ω.map (·.2), ∃ T, HasType P S Γ e T := by
  intro e he
  cases hr with
  | quantity _ _ ascending _ origins _ =>
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    have owner := origins x.1
    rw [ownerOf_some ascending (a := x.2) hx] at owner
    obtain ⟨_, _, -, -, htyped⟩ := origin_some owner
    exact ⟨_, htyped⟩

theorem measured_operands {Γ : Scope} {op : Operator} {es : List Term} {X : MeasureOf}
    {η : List (Nat × Taken Term)} {T : Ty} (hr : RuleType P S Γ (.measured op es X η) T) :
    (∀ e ∈ es, ∃ T, HasType P S Γ e T) ∧
      ∀ e ∈ η.filterMap (·.2.term), ∃ T, HasType P S Γ e T := by
  cases hr with
  | measured h _ _ named => exact ⟨types_mem h, named_typed named⟩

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

theorem total_operands {Γ : Scope} {F : Nat} {η : List (Nat × Taken Term)} {e b : Term} {T : Ty}
    (hr : RuleType P S Γ (.total F η e b) T) :
    Operated P S Γ e b ∧ ∀ s ∈ η.filterMap (·.2.term), ∃ T, HasType P S Γ s T := by
  cases hr with
  | total hd he hb _ named => exact ⟨⟨hd, _, _, _, he, hb⟩, named_typed named⟩

/-! ## The literals of a program are within the limits -/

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
  | measured op es X η =>
    obtain ⟨he, hω⟩ := measured_operands hr
    rcases List.mem_append.mp hs with hs | hs
    · exact .inr ⟨Γ, hω s hs⟩
    · exact .inr ⟨Γ, he s hs⟩
  | junction β es => cases hr with | junction ht => exact .inr ⟨Γ, _, ht s hs⟩
  | choose d bs =>
    cases hr with
    | choose _ hd hc hb =>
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
  | quantity n F u ω => exact .inr ⟨Γ, owners_typed hr s hs⟩
  | magnitude e F u =>
    cases hr with
    | magnitude ht => exact .inr ⟨Γ, _, List.mem_singleton.mp hs ▸ ht⟩
    | magnitudeIntermediate ht => exact .inr ⟨Γ, _, List.mem_singleton.mp hs ▸ ht⟩
  | total F η e b =>
    obtain ⟨⟨-, E, n, E', he, hb⟩, hω⟩ := total_operands hr
    rcases List.mem_append.mp hs with hs | hs
    · exact .inr ⟨Γ, hω s hs⟩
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

/-- What the limits of values rest on: the literals of the program, and the values of the
request. -/
structure Limited (P : Program) (σ : Request) : Prop where
  instant : σ.instant.Valid
  body : ∀ (f : Nat) (D : Definition) q, P.definitions[f]? = some D → q ∈ D.results →
    Literals q.body
  default : ∀ (f : Nat) (D : Definition) (p : Parameter) t, P.definitions[f]? = some D →
    p ∈ D.parameters → p.default = some t → Literals t
  owner : ∀ (f : Nat) (D : Definition) (p : Parameter) F ω (t : Nat × Term),
    P.definitions[f]? = some D → p ∈ D.parameters → p.measure = some (F, ω) → t ∈ ω →
    Literals t.2
  condition : ∀ (f : Nat) (D : Definition) (p : Parameter) c, P.definitions[f]? = some D →
    p ∈ D.parameters → c ∈ p.predicates → Literals c.condition
  provider : ∀ (f : Nat) (D : Definition) b, P.definitions[f]? = some D → b ∈ D.providers →
    Literals b.2
  root : ∀ t ∈ P.implicits, Literals t
  scale : ∀ F u ds (d : Nat × Term), P.unit F u = some (.dynamic ds) → d ∈ ds → Literals d.2
  given : ∀ k g offset F W scale v, σ k = some g → (∀ x ∈ W, GoodThunk x.2) →
    offset = σ.instant.offset → givenOut offset F W scale g = some (.value v) → Good v

theorem item_good {s : Date} (hs : s.Valid) {F : Nat} {W : List (Nat × Thunk)}
    {scale : Nat → Except Cause ℚ} (hW : ∀ x ∈ W, GoodThunk x.2) :
    ∀ {g : GivenItem} {E : Base} {v : Value}, ItemShape P g E →
      itemOut s.offset F W scale g = .value v → Good v := by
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
    obtain ⟨_, ho⟩ := onScale_value ho
    obtain ⟨rfl, -, hf⟩ := inUnit_value ho
    exact .measure hf hW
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
    exact literals_of ((hP.definitions f D hD).results r q hr).2.2
  · intro f D p t hD hp ht
    obtain ⟨x, hx⟩ := List.mem_iff_getElem?.mp hp
    obtain ⟨L, -, h⟩ := ((hP.definitions f D hD).parameters x p hx).default t ht
    exact literals_of h
  · intro f D p F ω t hD hp hm ht
    obtain ⟨x, hx⟩ := List.mem_iff_getElem?.mp hp
    have hf := ((hP.definitions f D hD).parameters x p hx).fits
    cases hT : (S.parameter f x).base.measured with
    | none => cases hm.symm.trans (hf.plain hT)
    | some m =>
      obtain ⟨_, _, -, hπ, -⟩ := hf.spelled m F ω t.1 t.2 hT hm ht
      exact literals_path hπ
  · intro f D p c hD hp hc
    obtain ⟨x, hx⟩ := List.mem_iff_getElem?.mp hp
    exact literals_of (((hP.definitions f D hD).parameters x p hx).predicates c hc)
  · intro f D b hD hb
    obtain ⟨-, -, L, -, h⟩ := (hP.definitions f D hD).providers b hb
    exact literals_of h
  · intro t ht
    obtain ⟨g, hg⟩ := List.mem_iff_getElem?.mp ht
    obtain ⟨-, -, -, L, -, h⟩ := hP.implicits g t hg
    exact literals_of h
  · intro F u ds d hu hd
    obtain ⟨-, -, h⟩ := hP.units F u _ hu
    obtain ⟨-, L, -, h⟩ := h d hd
    exact literals_of h
  · intro k g offset F W scale v hg hW ho h
    subst ho
    obtain ⟨T, hT⟩ := hσ.constrained k (by rw [hg]; simp)
    have hs : g ≠ .invalid := by
      rintro rfl
      cases h
    cases shaped hσ hg hT hs with
    | item hi => exact item_good hσ.instant hW hi (Option.some.inj h)
    | list _ _ _ hi =>
      obtain ⟨vs, e, rfl⟩ := listOf_value (Option.some.inj h)
      refine .list fun ℓ hℓ => ?_
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hℓ
      have hm : Outcome.value u ∈ vs.map Outcome.value := List.mem_map.mpr ⟨u, hu, rfl⟩
      rw [← e] at hm
      obtain ⟨x, hx, hxu⟩ := List.mem_map.mp hm
      exact .ready (item_good hσ.instant hW (hi x hx) hxu)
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

/-- The owners that a measure literal or a parameter names are within the limits. -/
theorem good_named {Φ : Frame} {ω : List (Nat × Term)} (hΦ : GoodFrame Φ)
    (h : ∀ t ∈ ω, Literals t.2) : ∀ x ∈ Φ.named ω, GoodThunk x.2 := by
  intro x hx
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
  exact .term hΦ (h t ht)

/-- The owners of a value within the limits are. -/
theorem good_owners {q : ℚ} {X : MeasureOf} {W : List (Nat × Thunk)} (h : Good (.measure q X W)) :
    ∀ x ∈ W, GoodThunk x.2 := by
  cases h with | measure _ h => exact h

theorem good_owner {v : Value} {G : Nat} {ℓ : Thunk} (hv : Good v) (h : v.owner G = some ℓ) :
    GoodThunk ℓ := by
  cases v with
  | measure q X W => exact good_owners hv _ (ownerOf_mem h)
  | _ => cases h

/-- The owners of a result are within the limits: those of operands, and the terms named. -/
theorem good_taken {Φ : Frame} {vs : List Value} {η : List (Nat × Taken Term)}
    {W : List (Nat × Thunk)} (hΦ : GoodFrame Φ) (hvs : ∀ v ∈ vs, Good v)
    (hη : ∀ t ∈ η.filterMap (·.2.term), Literals t) (h : Φ.taken vs η = some W) :
    ∀ x ∈ W, GoodThunk x.2 := by
  intro x hx
  rcases taken_from h x hx with ⟨j, -, e⟩ | ⟨ω, hω, e⟩
  · obtain ⟨v, hv, e⟩ := Option.bind_eq_some_iff.mp e
    exact good_owner (hvs v (List.mem_of_getElem? hv)) e
  · rw [e]
    exact .term hΦ (hη ω (List.mem_filterMap.mpr ⟨_, hω, rfl⟩))

/-- A term has a value within the limits, in a frame of what is. -/
theorem good (hL : Limited P σ) {Φ : Frame} {t : Term} {o : Outcome} (h : Evaluates P σ Φ t o) :
    GoodTerm Φ t o := by
  apply @Evaluates.rec P σ
    (fun Φ t o _ => GoodTerm Φ t o)
    (fun _ _ _ _ _ _ => True)
    (fun _ _ _ => True)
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
    rename_i hs _
    intro hΦ ht v e
    subst e
    obtain ⟨scale, hv⟩ := scaled_value hs
    obtain ⟨_, hv⟩ := onScale_value (Option.some.inj hv)
    obtain ⟨rfl, -, hf⟩ := inUnit_value hv
    exact .measure hf (good_named hΦ fun t h =>
      literals_part ht (List.mem_map.mpr ⟨t, h, rfl⟩))
  case magnitude =>
    intros
    rename_i hs _ _
    intro _ _ v e
    subst e
    obtain ⟨scale, hv⟩ := scaled_value hs
    obtain ⟨_, hv⟩ := onScale_value (Option.some.inj hv)
    obtain ⟨rfl, hf⟩ := magnitudeIn_value hv
    exact .number hf
  case noMagnitude =>
    intros
    rename_i hn _
    exact fun _ _ => good_without hn
  case measured =>
    intros
    rename_i hs ih
    intro hΦ ht v e
    subst e
    obtain ⟨vs, hvs, hv⟩ := strict_value hs
    have hg := walk_operands hΦ ht (fun _ h => List.mem_append_right _ h) ih hvs
    obtain ⟨W, q, hW, ha, rfl⟩ := wrapped_value hv
    exact .measure (good_number (applied_good hg ha))
      (good_taken hΦ hg (fun t h => literals_part ht (List.mem_append_left _ h)) hW)
  case total =>
    intros
    rename_i hs ih1 ih2
    intro hΦ ht v e
    subst e
    obtain ⟨vs, hvs, hv⟩ := strict_value hs
    have hl := good_list (ih1 hΦ (literals_part ht (by simp [Term.parts])) _ rfl)
    have hg := walk_bodies hΦ (literals_part ht (by simp [Term.parts])) hl ih2 hvs
    obtain ⟨W, q, hW, ha, rfl⟩ := summed_value hv
    have h0 : Good (.number 0) := by
      have := amount_good (k := .number) (n := 0) (by norm_num)
      exact_mod_cast this
    exact .measure (good_number (fold_good h0 (bases_good hg) ha))
      (good_taken hΦ (vs := []) (fun _ h => by cases h)
        (fun t h => literals_part ht (List.mem_append_left _ h)) hW)
  case noAddends =>
    intros
    rename_i hn _
    exact fun _ _ => good_without hn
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
    exact hL.given _ _ _ _ [] _ v hg (fun _ h => by cases h) rfl ho
  case measures =>
    intros
    rename_i hg _ hm hs _
    rintro hi ⟨D, hD, hp⟩ v e
    subst e
    obtain ⟨scale, hv⟩ := scaled_value hs
    exact hL.given _ _ _ _ _ _ v hg
      (good_named (good_frame hi) fun t h => hL.owner _ D _ _ _ t hD hp hm h) rfl hv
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
  | parameter hi =>
    exact good hL (h.meets (Instance.frame _) rfl) (good_frame hi) literals_parameter
  | @«given» i x hi =>
    cases h with
    | mk hr _ =>
      cases hr with
      | «given» hD hp hr =>
        cases hr with
        | plain hg _ _ ho =>
          intro v e
          exact hL.given _ _ _ _ [] _ v hg (fun _ h => by cases h) rfl
            (ho.trans (congrArg some e))
        | measures hg _ hm hs =>
          rintro v rfl
          obtain ⟨scale, hv⟩ := sized_value hs
          exact hL.given _ _ _ _ _ _ v hg (good_named (good_frame hi)
            fun t h => hL.owner _ _ _ _ _ t hD (List.mem_of_getElem? hp) hm h) rfl hv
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
    (hl : ∀ ℓ ∈ ls, GoodThunk ℓ) :
    ∀ s ∈ ls.map (fun ℓ => Site.term (Φ.extend ℓ) b), GoodSite s := by
  intro s h
  obtain ⟨ℓ, hℓ, rfl⟩ := List.mem_map.mp h
  exact .term (good_extend hΦ (hl ℓ hℓ)) hb

theorem good_forced {ℓ : Thunk} {o : Outcome} {rs : List Read} (h : Forced ℓ o rs)
    (hℓ : GoodThunk ℓ) : AllSites GoodSite rs := by
  cases h with
  | ready => exact allSites_nil
  | term => exact allSites_one (good_thunk_site hℓ)

theorem good_forced_all {ℓs : List Thunk} {os : List Outcome} {rs : List Read}
    (h : ForcedAll ℓs os rs) : (∀ ℓ ∈ ℓs, GoodThunk ℓ) → AllSites GoodSite rs := by
  induction h with
  | done => exact fun _ => allSites_nil
  | stop hf => exact fun hl => good_forced hf (hl _ List.mem_cons_self)
  | go _ hf _ ih =>
    intro hl r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact good_forced hf (hl _ List.mem_cons_self) r hr
    · exact ih (fun ℓ h => hl ℓ (List.mem_cons_of_mem _ h)) r hr

/-- The sites that sizing reads are of what is within the limits, when the owners are. -/
theorem good_sized (hL : Limited P σ) {F : Nat} {us : List Nat} {W : List (Nat × Thunk)}
    {f : (Nat → Except Cause ℚ) → Option Outcome} {o : Outcome} {rs : List Read}
    (h : Sized P F W us f o rs) (hd : AllDerived P σ rs) (hW : ∀ x ∈ W, GoodThunk x.2) :
    AllSites GoodSite rs := by
  have owners : ∀ {ℓs : List Thunk}, (P.sizing F us).mapM (ownerOf W) = some ℓs →
      ∀ ℓ ∈ ℓs, GoodThunk ℓ := by
    intro ℓs h ℓ hℓ
    obtain ⟨G, -, hG⟩ := MeaningScales.left_of (MeaningScales.of_mapM h) ℓ hℓ
    exact hW _ (ownerOf_mem hG)
  cases h with
  | unowned hℓ hf _ => exact good_forced_all hf (owners hℓ)
  | @scales _ ws ts _ _ _ hℓ hf ht hs =>
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact good_forced_all hf (owners hℓ) r hr
    have forced : AllMeet P σ _ := fun r h => (hd r (List.mem_append_left _ h)).meets
    -- Every owner that is forced to an instance is within the limits.
    have instances : ∀ w ∈ ws, GoodInstance w := by
      intro w hw
      have values := MeaningScales.forced_owners hℓ (hf.forcings forced)
      obtain ⟨G, -, ℓ, hG, h⟩ := MeaningScales.left_of values w hw
      have good_ℓ := hW _ (ownerOf_mem hG)
      cases h with
      | ready => cases good_ℓ with | ready h => exact good_instance h
      | term he => cases good_ℓ with | term hΦ ht => exact good_instance (good hL he hΦ ht _ rfl)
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
      exact .term (good_frame (instances w hw))
        (hL.scale _ _ ds d hu (List.mem_of_find?_eq_some hdm))
    · cases hy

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
      | request _ hg _ _ ho => exact hL.given _ _ _ _ [] _ _ hg (fun _ h => by cases h) rfl ho
      | measures _ hg _ hm' hs =>
        obtain ⟨scale, hv⟩ := scaled_value hs
        exact hL.given _ _ _ _ _ _ _ hg (good_named (good_frame hi)
          fun t h => hL.owner _ _ _ _ _ t hD hp' hm' h) rfl hv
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
      exact good_sized hL h hd (good_named (good_frame hi)
        fun t h => hL.owner _ _ _ _ _ t hD (List.mem_of_getElem? hp) hm h)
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
    exact good_sized hL h hd (good_named hΦ fun t h =>
      literals_part ht (List.mem_map.mpr ⟨t, h, rfl⟩))
  | @magnitude Φ e F u _ _ h =>
    obtain ⟨hΦ, ht⟩ := good_frame_of hs
    have he : Literals e := literals_part ht (by simp [Term.parts])
    refine headed_sites h hd (.term hΦ he) ?_
    rintro v rs hD ⟨q, X, W, rfl, h⟩ hd'
    exact good_sized hL h hd' (good_owners (good hL hD.evaluates hΦ he _ rfl))
  | measured h =>
    obtain ⟨hΦ, ht⟩ := good_frame_of hs
    exact strictly_sites h (good_parts hΦ ht fun _ h => List.mem_append_right _ h)
  | @total Φ F η e b _ _ h =>
    obtain ⟨hΦ, ht⟩ := good_frame_of hs
    have he : Literals e := literals_part ht (by simp [Term.parts])
    refine headed_sites h hd (.term hΦ he) ?_
    rintro v rs hD ⟨ls, rfl, h⟩ _
    have hl := good_list (good hL hD.evaluates hΦ he _ rfl)
    exact strictly_sites h (good_bodies hΦ (literals_part ht (by simp [Term.parts])) hl)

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
    Good u := by
  cases h with
  | self => exact hv
  | element hℓ hf =>
    cases good_list hv _ hℓ with
    | ready h => cases hf; exact h
    | term hΦ ht => cases hf with | term he => exact good hL he hΦ ht _ rfl

/-- What a value of a site that an evaluation reaches yields is within the limits, also in what it
holds. -/
theorem reached_good (hP : ProgramTyped P S) (hσ : RequestTyped P S σ) {s : Site} {v u : Value}
    (hs : Reached P σ s) (hv : Derives P σ s (.value v)) (hu : Yields P σ v u) : Good u := by
  obtain ⟨t, ht, hts⟩ := hs
  have hL := limited hP hσ
  exact good_yields hL hu (good_site_value hL (good_demanded hL hts (good_swept hL ht)) hv v rfl)

end MeaningTypes

open MeaningTypes in
/-- Every value of a site that an evaluation reaches, and every value of an element of a list, is
within the limits. -/
theorem values_within {P : Program} {S : Signature} {σ : Request} : ValuesWithin P S σ :=
  fun hP hσ _ _ _ hs hv hu => good_within (reached_good hP hσ hs hv hu)

end Lemma.Meaning
